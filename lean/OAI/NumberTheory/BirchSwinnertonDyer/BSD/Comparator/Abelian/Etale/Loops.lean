module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Abelian.Etale.Values

/-!
# Reading characters from a single splitting cover
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Abelian.Etale

open CategoryTheory Limits AlgebraicGeometry
open BSDSpec.Abelian.Etale

variable {A B : Sh} {X Y Z : Scheme.{0}} {m n : ℕ}

def constantI : ZMod m →+ Sec (I m) X := ι.comp basic

lemma constantI_res (f : X ⟶ Y) (a : ZMod m) :
    res f (constantI a) = constantI a := by
  change res f (ι (basic a)) = ι _
  rw [← ι_res,res_basic]

lemma constantI_inj (x : X) : Function.Injective (constantI (m := m) (X := X)) :=
  ι_inj.comp (basic_inj x)

lemma π_constantI (a : ZMod m) : π (X := X) (constantI a) = 0 :=
  (π_zero _).mpr ⟨_,rfl⟩

lemma constantI_of [ConnectedSpace X] (s : Sec (I m) X) (h : π s = 0) :
    ∃ a, constantI a = s := by
  obtain ⟨t,rfl⟩ := (π_zero s).mp h
  obtain ⟨a,rfl⟩ := basic_bij.2 t
  exact ⟨a,rfl⟩

/-- At class c, the period at a deck transformation t of f. When Y is
connected this is unique if it exists. It exists if c becomes trivial
on Y. -/
def Hears (c : FinH X m) (f : Y ⟶ X) (t : Y ⟶ Y) (a : ZMod m) : Prop :=
  ∃ z s, δ z = c ∧ π s = res f z ∧ res t s - s = constantI a

variable {c : FinH X m} {f : Y ⟶ X} {t : Y ⟶ Y} {a : ZMod m}

lemma Hears.any [ConnectedSpace Y] (h : Hears c f t a) (ht : t ≫ f = f)
    (z) (hz : δ z = c) (s) (hs : π s = res f z) :
    res t s - s = constantI a := by
  obtain ⟨z',s',rfl,e,h'⟩ := h
  obtain ⟨u,d⟩ := (δ_zero (z-z')).mp (by rw [map_sub,hz,sub_self])
  obtain ⟨b,g⟩ := constantI_of (s - s' - res f u) (by
    rw [map_sub,map_sub,hs,e,π_res,d,map_sub,sub_self])
  rw [← h']
  have k := constantI_res t b
  rw [g,map_sub,map_sub,← res_comp,ht] at k
  rw [sub_left_inj] at k
  rw [← sub_eq_zero, sub_sub_sub_comm, k, sub_self]

lemma Hears.unique [ConnectedSpace Y] {b} (h : Hears c f t a)
    (h' : Hears c f t b) (ht : t ≫ f = f) : a = b := by
  obtain ⟨z,s,hz,hs,e⟩ := h'
  exact constantI_inj (Classical.ofNonempty : Y) ((h.any ht z hz s hs).symm.trans e)

lemma Hears.pullBack (h : Hears c f t a) {U : Scheme.{0}}
    (g : U ⟶ Z) (t' : U ⟶ U) (i : Z ⟶ X) (j : U ⟶ Y)
    (sq : g ≫ i = j ≫ f) (e : t' ≫ j = j ≫ t) :
    Hears (pre m i c) g t' a := by
  obtain ⟨z,s,rfl,d,k⟩ := h
  refine ⟨_,res j s,δ_res i z,?_,?_⟩
  · rw [π_res,d,← res_comp,← sq,res_comp]
  · rw [← res_comp,e,res_comp,← map_sub,k,constantI_res]

lemma pre_id (d : FinH X m) : pre m (𝟙 X) d = d := by
  obtain ⟨z,rfl⟩ := δ_surj d
  rw [← δ_res,res_id]

lemma Hears.refine (h : Hears c f t a)
    (g : Z ⟶ X) (t' : Z ⟶ Z) (j : Z ⟶ Y)
    (sq : j ≫ f = g) (e : t' ≫ j = j ≫ t) :
    Hears c g t' a :=
  pre_id c ▸ h.pullBack g t' (𝟙 X) j (by rw [Category.comp_id,sq]) e

lemma Hears.red (h : Hears c f t a) (d : n ∣ m) :
    Hears (reduce d c) f t (ZMod.castHom d _ a) := by
  obtain ⟨z,s,rfl,e,k⟩ := h
  refine ⟨_,send (through d) s,δ_switch d z,?_,?_⟩
  · rw [through_π,e, send_res]
  · rw [← send_res,← map_sub,k]
    change send _ (ι (basic a)) = _
    rw [through_ι, red_basic]
    rfl

variable {D : Type} [AddCommGroup D]

/-- A connected single-cover presentation at modulus m, with free translation action
transitive on fiber products locally and killing H¹ upstairs. -/
structure Loop (X : Scheme.{0}) (m : ℕ) (D : Type) [AddCommGroup D] where
  connected : ConnectedSpace X
  p : X ⟶ X
  et : Etale p
  surj : Surjective p
  shift : D → (X ⟶ X)
  zero : shift 0 = 𝟙 X
  add d d' : shift (d + d') = shift d ≫ shift d'
  deck d : shift d ≫ p = p

  free {T : Scheme.{0}} (x : T ⟶ X) (t : T) :
    Function.Injective (fun d => x ≫ shift d)
  transitive {T : Scheme.{0}} (x y : T ⟶ X) (h : x ≫ p = y ≫ p) (t : T) :
    ∃ (U : Scheme.{0}) (g : U ⟶ T) (d : D),
      g ≫ y = g ≫ x ≫ shift d ∧ Etale g ∧ t ∈ Set.range g
  silent c : pre m p c = 0

namespace Loop

variable (L : Loop X m D)

attribute [instance] et surj

lemma catches (c : FinH X m) :
    ∃ z s, δ z = c ∧ π s = res L.p z := by
  obtain ⟨z,rfl⟩ := δ_surj c
  obtain ⟨s,e⟩ := (δ_zero (res L.p z)).mp (by rw [δ_res,silent])
  exact ⟨_,_,rfl,e⟩

lemma hears_exists (c : FinH X m) (d : D) : ∃ a, Hears c L.p (L.shift d) a := by
  have := L.connected
  obtain ⟨z,s,rfl,e⟩ := L.catches c
  obtain ⟨a,k⟩ := constantI_of (res (L.shift d) s - s) (by
    rw [map_sub,π_res,e,← res_comp,deck,sub_self])
  exact ⟨a,z,s,rfl,e,k.symm⟩

def sound (c : FinH X m) (d : D) : ZMod m := (L.hears_exists c d).choose

lemma hears (c : FinH X m) (d : D) : Hears c L.p (L.shift d) (L.sound c d) :=
  (L.hears_exists c d).choose_spec

lemma sound_eq (d : D) (h : Hears c L.p (L.shift d) a) : L.sound c d = a :=
  have := L.connected
  (L.hears c d).unique h (L.deck d)

def melody : FinH X m →+ D →+ ZMod m :=
  .mk' (fun c => .mk' (L.sound c) (by
    intro d d'
    have := L.connected
    obtain ⟨z,s,hz,hs⟩ := L.catches c
    have k (d) := (L.hears c d).any (L.deck d) z hz s hs
    refine L.sound_eq _ ⟨z,s,hz,hs,?_⟩
    rw [add,res_comp,map_add, ← k d,
      ← constantI_res (L.shift d) (L.sound c d'), ← k, map_sub]
    abel))
    (by
      intro c c'; ext d
      change L.sound _ _ = L.sound _ _ + L.sound _ _
      obtain ⟨z,s,hz,hs,e⟩ := L.hears c d
      obtain ⟨z',s',hz',hs',e'⟩ := L.hears c' d
      exact L.sound_eq _ ⟨z+z',s+s',by rw [map_add,hz,hz'],
        by rw [map_add,map_add,hs,hs'],
        by rw [map_add,add_sub_add_comm,e,e',map_add]⟩)

lemma of_fixed (s : Sec A X) (h : ∀ d, res (L.shift d) s = s) :
    ∃ t, res L.p t = s := by
  refine descend _ _ fun T x y e => local_ext fun t => ?_
  obtain ⟨U,g,d,k,a,b⟩ := L.transitive x y e t
  exact ⟨_,g, by rw [← res_comp g y,k,res_comp,res_comp,h],a,b⟩

lemma melody_inj : Function.Injective L.melody := by
  rw [injective_iff_map_eq_zero]
  intro c h
  have := L.connected
  obtain ⟨z,s,rfl,e⟩ := L.catches c
  obtain ⟨t,rfl⟩ := L.of_fixed s (fun d => by
    have h0 : L.sound (δ z) d = 0 := DFunLike.congr_fun h d
    rw [← sub_eq_zero,(L.hears _ d).any (L.deck d) z rfl _ e,h0,map_zero])
  exact (δ_zero _).mpr ⟨t,res_inj L.p ((π_res ..).symm.trans e)⟩

lemma assign (χ : D →+ ZMod m) (T : Scheme.{0}) :
    ∃ a : (T ⟶ X) → Sec (I m) T, ∀ d x,
      a (x ≫ L.shift d) - a x = constantI (χ d) := by
  cases isEmpty_or_nonempty T
  · exact ⟨fun _ => 0,fun _ _ => local_ext (fun t => isEmptyElim t)⟩
  let R (x : T ⟶ X) := Set.range (fun d => x ≫ L.shift d)
  have ne (x) : (R x).Nonempty := ⟨_,0,rfl⟩
  choose g e using fun x => (ne x).choose_spec
  refine ⟨fun x => -constantI (χ (g x)),fun d x => ?_⟩
  have k : R (x ≫ L.shift d) = R x := by
    ext y
    constructor
    · rintro ⟨b,rfl⟩; exact ⟨d+b,by beta_reduce; rw [add,Category.assoc]⟩
    · rintro ⟨b,rfl⟩
      exact ⟨-d+b,by beta_reduce; rw [Category.assoc, ← add,add_neg_cancel_left]⟩
  have chosen {S S' : Set (T ⟶ X)} (h : S.Nonempty) (h' : S'.Nonempty)
      (e : S = S') : h.choose = h'.choose := by cases e; rfl
  have eq : d + g (x ≫ L.shift d) = g x := by
    apply L.free x Classical.ofNonempty
    dsimp only at e ⊢
    rw [add, ← Category.assoc, e, e]
    exact chosen _ _ k
  beta_reduce
  rw [← eq,map_add,map_add]; abel

lemma melody_surj : Function.Surjective L.melody := by
  intro χ
  choose a h using L.assign χ
  obtain ⟨s,hs⟩ := integrate a
  have k (d) : res (L.shift d) s - s = constantI (χ d) :=
    hs _ _ fun T x => by rw [h,constantI_res]
  obtain ⟨z,hz⟩ := L.of_fixed (π s) (fun d => by
    rw [← sub_eq_zero, ← π_res,← map_sub,k,π_constantI])
  exact ⟨δ z, DFunLike.ext _ _ (fun d => L.sound_eq d ⟨z,s,rfl,hz.symm,k d⟩)⟩

def hear : FinH X m ≃+ (D →+ ZMod m) :=
  AddEquiv.ofBijective L.melody ⟨L.melody_inj,L.melody_surj⟩

lemma hear_pre (u : X ⟶ X) (sq : L.p ≫ u = u ≫ L.p)
    (d d') (e : L.shift d ≫ u = u ≫ L.shift d') (c : FinH X m) :
    L.hear (pre m u c) d = L.hear c d' :=
  L.sound_eq d ((L.hears c d').pullBack _ _ _ _ sq e)

lemma hear_red {E : Type} [AddCommGroup E] (K : Loop X n E)
    (h : n ∣ m) (u : X ⟶ X) (sq : u ≫ K.p = L.p)
    (d d') (e : L.shift d ≫ u = u ≫ K.shift d') (c : FinH X m) :
    K.hear (reduce h c) d' = ZMod.castHom h _ (L.hear c d) :=
  have := L.connected
  ((K.hears (reduce h c) d').refine _ _ _ sq e).unique
    ((L.hears c d).red h) (L.deck d)

end Loop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Abelian.Etale
