module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Cx
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Čech complexes with arbitrary coefficients

All words, no sorting or alternation required. The alternating differential
is written recursively, termwise inside a larger intersection.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG.Cech

open Function Set

universe u

variable {ι κ : Type} {m n : ℕ}

abbrev Word (ι : Type) (n : ℕ) := Fin n → ι

abbrev cons (i : ι) (v : Word ι n) : Word ι (n+1) := Fin.cons i v

lemma range_tail (w : Word ι (n+1)) : range (Fin.tail w) ⊆ range w := by
  rintro _ ⟨j,rfl⟩
  exact ⟨j.succ,rfl⟩

lemma range_cons (i : ι) (v : Word ι n) : range v ⊆ range (cons i v) := by
  rintro _ ⟨j,rfl⟩
  exact ⟨j.succ,Fin.cons_succ ..⟩

lemma range_cons_mono (i : ι) {v : Word ι m} {w : Word ι n}
    (h : range v ⊆ range w) : range (cons i v) ⊆ range (cons i w) := by
  rintro _ ⟨j,rfl⟩
  cases j using Fin.cases with
  | zero => exact ⟨0,by simp [cons]⟩
  | succ j =>
    simp only [cons,Fin.cons_succ]
    exact range_cons _ _ (h ⟨_,rfl⟩)

lemma range_comp_mono (f : ι → κ) {v : Word ι m} {w : Word ι n}
    (h : range v ⊆ range w) : range (f ∘ v) ⊆ range (f ∘ w) := by
  rw [range_comp,range_comp]; exact image_mono h

section

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- Constant coefficient alternating differential. -/
def alt : ∀ {n : ℕ}, (Word ι n → M) → (Word ι (n+1) → M)
  | 0, c, w => c (Fin.tail w)
  | _+1, c, w => c (Fin.tail w) - alt (c ∘ cons (w 0)) (Fin.tail w)

lemma alt_cons (c : Word ι (n+1) → M) (i) (v) :
    alt c (cons i v) = c v - alt (c ∘ cons i) v := by
  rw [alt,cons,Fin.cons_zero,Fin.tail_cons]

lemma alt_congr {c c' : Word ι n → M} {w}
    (h : ∀ v, range v ⊆ range w → c v = c' v) : alt c w = alt c' w := by
  induction n with
  | zero => rw [alt,alt]; exact h _ (range_tail _)
  | succ n ih =>
    rw [alt,alt,h _ (range_tail _)]
    apply congrArg (_ - ·)
    apply ih
    intro v hv
    have := range_cons_mono (w 0) hv
    rw [show cons (w 0) (Fin.tail w) = w from Fin.cons_self_tail w] at this
    exact h _ this

lemma alt_add (c d : Word ι n → M) : alt (c+d) = alt c + alt d := by
  funext w
  induction n with
  | zero => simp only [Pi.add_apply,alt]
  | succ n ih =>
    rw [Pi.add_apply,alt,alt,alt,Pi.add_apply,
      show (c+d) ∘ cons (w 0) = (c ∘ cons (w 0)) + (d ∘ cons (w 0)) from rfl,ih]
    exact add_sub_add_comm ..

lemma alt_map (c : Word ι n → M) (f : M →+ N) :
    alt (f ∘ c) = f ∘ alt c := by
  funext w
  induction n with
  | zero => simp only [comp_apply,alt]
  | succ n ih =>
    rw [comp_apply,alt,alt,comp_assoc,ih,map_sub]
    rfl

lemma alt_sub (c d : Word ι n → M) : alt (c-d) = alt c - alt d := by
  rw [eq_sub_iff_add_eq,←alt_add,sub_add_cancel]

lemma alt_sq (c : Word ι n → M) : alt (alt c) = 0 := by
  induction n with
  | zero =>
    funext w
    simp only [alt,comp_apply,Pi.zero_apply]
    rw [sub_eq_zero]
    exact congrArg c (Subsingleton.elim ..)
  | succ n ih =>
    funext w
    rw [alt,show alt c ∘ cons (w 0) = c - alt (c ∘ cons (w 0)) from funext (alt_cons c (w 0)),
      alt_sub,ih,sub_zero,sub_self,Pi.zero_apply]

lemma alt_pull (c : Word ι n → M) (g : κ → ι) (w) :
    alt c (g ∘ w) = alt (fun v ↦ c (g ∘ v)) w := by
  induction n with
  | zero => rw [alt,alt,Fin.comp_tail]
  | succ n ih =>
    rw [alt,alt,←Fin.comp_tail,ih]
    have e : ((fun v ↦ c (g ∘ v)) ∘ cons (w 0)) =
        fun v ↦ (c ∘ cons ((g ∘ w) 0)) (g ∘ v) := by
      funext v; exact congrArg c (Fin.comp_cons ..)
    rw [e]

end

structure Coeff (R : Type) [CommRing R] (ι : Type) where
  val : ∀ {n}, Word ι n → Type u
  [add : ∀ {n} (w : Word ι n), AddCommGroup (val w)]
  [mod : ∀ {n} (w : Word ι n), Module R (val w)]
  res : ∀ {m n} {v : Word ι m} {w : Word ι n},
    range v ⊆ range w → val v →ₗ[R] val w
  res_self : ∀ {n} {w : Word ι n} (x : val w), res Subset.rfl x = x
  res_res : ∀ {l m n} {u : Word ι l} {v : Word ι m} {w : Word ι n}
    (h : range v ⊆ range w) (k : range u ⊆ range v) (x : val u),
    res h (res k x) = res (k.trans h) x

attribute [instance] Coeff.add Coeff.mod

namespace Coeff

variable {R : Type} [CommRing R]
variable (F : Coeff.{u} R ι)

abbrev Term (n : ℕ) := (w : Word ι n) → F.val w

open Classical in
def atWord (w : Word ι m) : F.Term n →ₗ[R] (Word ι n → F.val w) where
  toFun c v := if h : range v ⊆ range w then F.res h (c v) else 0
  map_add' c d := by
    funext v; by_cases h : range v ⊆ range w <;> simp [h]
  map_smul' a c := by
    funext v; by_cases h : range v ⊆ range w <;> simp [h]

lemma atWord_val (c : F.Term n) {w : Word ι m} {v : Word ι n} (h : range v ⊆ range w) :
    F.atWord w c v = F.res h (c v) := by
  classical
  exact dite_eq_left h

def δ (n : ℕ) : F.Term n →ₗ[R] F.Term (n+1) where
  toFun c w := alt (F.atWord w c) w
  map_add' c d := by funext w; rw [map_add,alt_add]; rfl
  map_smul' a c := by
    funext w; rw [map_smul]
    exact congrFun (alt_map (F.atWord w c)
      (a • LinearMap.id (R:=R)).toAddMonoidHom) w

lemma δ_val (c : F.Term n) (w) :
    F.δ n c w = alt (F.atWord w c) w := rfl

lemma res_δ (c : F.Term n) {w : Word ι m} {v : Word ι (n+1)}
    (h : range v ⊆ range w) :
    F.res h (F.δ n c v) = alt (F.atWord w c) v := by
  refine (congrFun (alt_map (F.atWord v c) (F.res h).toAddMonoidHom) v).symm.trans ?_
  apply alt_congr
  intro u k
  change F.res h (F.atWord v c u) = _
  rw [F.atWord_val _ k,F.atWord_val _ (k.trans h),F.res_res]

lemma δ_sq (c : F.Term n) : F.δ _ (F.δ _ c) = 0 := by
  funext w
  rw [δ_val]
  refine Eq.trans ?_ (congrFun (alt_sq (F.atWord w c)) w)
  apply alt_congr
  intro v h
  rw [F.atWord_val _ h,F.res_δ]

def cx : Cx R where
  obj n := F.Term (n+1)
  d n := F.δ (n+1)
  dd x := F.δ_sq x

lemma δ_zero (c : F.Term 0) (w : Word ι 1) :
    F.δ _ c w = F.res (range_tail w) (c (Fin.tail w)) := by
  rw [δ_val,alt,F.atWord_val _ (range_tail w)]

abbrev fst (w : Word ι 2) : Word ι 1 := cons (w 0) (Fin.tail (Fin.tail w))

lemma range_fst (w : Word ι 2) : range (fst w) ⊆ range w := by
  rintro _ ⟨j,rfl⟩
  have hj : j = 0 := Subsingleton.elim ..
  exact ⟨0,by rw [hj,fst,cons,Fin.cons_zero]⟩

lemma δ_one (c : F.Term 1) (w : Word ι 2) :
    F.δ _ c w = F.res (range_tail w) (c (Fin.tail w)) - F.res (range_fst w) (c (fst w)) := by
  rw [δ_val,alt,alt,comp_apply,F.atWord_val _ (range_tail w),
    ←show fst w = cons _ _ from rfl,F.atWord_val _ (range_fst w)]

lemma exact_of_full (i : ι)
    (hi : ∀ {n} (w : Word ι n), Bijective (F.res (range_cons i w))) (n : ℕ) :
    Function.Exact (F.δ n) (F.δ (n+1)) := by
  intro c
  refine ⟨fun hc ↦ ?_,fun ⟨b,hb⟩ ↦ by rw [←hb,F.δ_sq]⟩
  choose b hb using fun v : Word ι n ↦ (hi v).2 (c (cons i v))
  refine ⟨b,?_⟩
  funext w
  have h := congrFun hc (cons i w)
  rw [F.δ_val,alt_cons,Pi.zero_apply,sub_eq_zero,F.atWord_val _ (range_cons i w)] at h
  apply (hi w).1
  rw [h,F.res_δ]
  apply alt_congr
  intro v k
  rw [F.atWord_val _ (k.trans (range_cons i w)),comp_apply,
    F.atWord_val _ (range_cons_mono i k),←hb v,F.res_res]

variable {S : Type} [CommRing S]
variable (G : Coeff.{u} S κ)

structure Map (φ : R →+* S) (g : κ → ι) where
  val : ∀ {n} (w : Word κ n), F.val (g ∘ w) →ₛₗ[φ] G.val w
  natural : ∀ {m n} {v : Word κ m} {w : Word κ n} (h : range v ⊆ range w) (x),
    G.res h (val v x) = val w (F.res (range_comp_mono g h) x)

namespace Map

variable {F G} {φ : R →+* S} {g : κ → ι} (f : F.Map G φ g)

def term (n : ℕ) : F.Term n →ₛₗ[φ] G.Term n where
  toFun c w := f.val w (c (g ∘ w))
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ LinearMap.map_smul' _ _ _

lemma comm (c : F.Term n) :
    G.δ n (f.term n c) = f.term _ (F.δ n c) := by
  funext w
  change alt (G.atWord w (f.term n c)) w = f.val w (alt (F.atWord (g ∘ w) c) (g ∘ w))
  rw [alt_pull]
  refine (alt_congr ?_).trans (congrFun (alt_map
    (fun v ↦ F.atWord (g ∘ w) c (g ∘ v)) (f.val w).toAddMonoidHom) w)
  intro v k
  rw [G.atWord_val _ k]
  change G.res k (f.val v _) = f.val w (F.atWord _ c _)
  rw [f.natural,F.atWord_val _ (range_comp_mono g k)]

def cx : F.cx.Map φ G.cx where
  f _ := f.term _
  commute := f.comm

lemma term_surjective (hg : Injective g) (h : ∀ w : Word κ n, Surjective (f.val w)) :
    Surjective (f.term n) := by
  intro y
  have hv : ∀ v : Word ι n, ∃ x : F.val v, ∀ w : Word κ n, ∀ e : v = g ∘ w,
      f.val w (e ▸ x) = y w := by
    intro v
    by_cases he : v ∈ range (fun w ↦ g ∘ w)
    · obtain ⟨w,rfl⟩ := he
      obtain ⟨x,hx⟩ := h w (y w)
      refine ⟨x,fun w' e ↦ ?_⟩
      obtain rfl := hg.comp_left e
      exact hx
    · exact ⟨0,fun w e ↦ False.elim (he ⟨w,e.symm⟩)⟩
  choose x hx using hv
  exact ⟨x,funext fun w ↦ hx _ w rfl⟩

lemma term_injective (hg : Surjective g) (h : ∀ w : Word κ n, Injective (f.val w)) :
    Injective (f.term n) := by
  intro x y e
  funext v
  choose w hw using fun j ↦ hg (v j)
  obtain rfl : g ∘ w = v := funext hw
  exact h w (congrFun e w)

lemma term_bijective (hg : Bijective g) (h : ∀ w : Word κ n, Bijective (f.val w)) :
    Bijective (f.term n) :=
  ⟨f.term_injective hg.2 (fun w ↦ (h w).1), f.term_surjective hg.1 (fun w ↦ (h w).2)⟩

end Map

abbrev Hom (F : Coeff.{u} R ι) (G : Coeff.{u} R κ) (g : κ → ι) :=
  F.Map G (RingHom.id R) g

lemma ses {A B C : Coeff.{u} R ι} (i : A.Hom B id) (p : B.Hom C id)
    (h : ∀ n (w : Word ι (n+1)), Injective (i.val w) ∧ Function.Exact (i.val w) (p.val w) ∧
        Surjective (p.val w)) :
    Cx.SES i.cx p.cx where
  inj n := i.term_injective surjective_id (fun w ↦ (h n w).1)
  surj n := p.term_surjective injective_id (fun w ↦ (h n w).2.2)
  ex n b := by
    constructor
    · intro hb
      have hb' (w : Word ι (n+1)) : p.val w (b w) = 0 := congrFun hb w
      choose a ha using fun w ↦ ((h n w).2.1 (b w)).mp (hb' w)
      exact ⟨a,funext ha⟩
    · rintro ⟨a,rfl⟩
      exact funext fun w ↦ ((h n w).2.1 _).mpr ⟨a w,rfl⟩

lemma mv {A C : Coeff.{u} R ι} {B D : Coeff.{u} R κ} {e : κ → ι}
    (f : A.Hom B e) (g : A.Hom C id) (h : B.Hom D id) (k : C.Hom D e) (he : Injective e)
    (sq : ∀ n (w : Word κ (n+1)) x, h.val w (f.val w x) = k.val w (g.val (e ∘ w) x))
    (hf : ∀ n (w : Word κ (n+1)), Bijective (f.val w))
    (hk : ∀ n (w : Word κ (n+1)), Bijective (k.val w))
    (hg : ∀ n (v : Word ι (n+1)), v ∉ range (fun w ↦ e ∘ w) → Bijective (g.val v)) :
    Cx.MV f.cx g.cx h.cx k.cx where
  comm {n} a := funext fun w ↦ sq n w _
  surj n := k.term_surjective he fun w ↦ (hk n w).2
  uniq {n} {a a'} h₁ h₂ := by
    funext v
    by_cases hv : v ∈ range (fun w ↦ e ∘ w)
    · obtain ⟨w,rfl⟩ := hv
      exact (hf n w).1 (congrFun h₁ w)
    · exact (hg n v hv).1 (congrFun h₂ v)
  glue {n} b c hbc := by
    obtain ⟨a,rfl⟩ := f.term_surjective he (fun w ↦ (hf n w).2) b
    have hv (v : Word ι (n+1)) : ∃ x, g.val v x = c v ∧ (v ∈ range (fun w ↦ e ∘ w) → x = a v) := by
      by_cases h : v ∈ range (fun w ↦ e ∘ w)
      · obtain ⟨w,rfl⟩ := h
        exact ⟨_, (hk n w).1 ((sq n w _).symm.trans (congrFun hbc w)), fun _ ↦ rfl⟩
      · obtain ⟨x,hx⟩ := (hg n v h).2 (c v)
        exact ⟨x,hx,fun h' ↦ False.elim (h h')⟩
    choose x hx hx' using hv
    exact ⟨x,funext (fun w ↦ congrArg (f.val w) (hx' _ ⟨w,rfl⟩)),funext hx⟩

end Coeff

end OAI.NumberTheory.BSD.RADCOM.AG.Cech
