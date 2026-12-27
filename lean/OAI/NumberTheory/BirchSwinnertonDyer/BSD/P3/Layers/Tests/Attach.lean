module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Tests.Layout
public import Mathlib.RingTheory.Finiteness.Defs

/-!
# Attaching free cells

Fill in a map from a cell complex to X, by killing cohomology of the
cone, stage by stage.

At stage k, for active degree i with enough slots, we
attach along cycles (z,y) generating for the cone in degree i.
Here z is a cycle of degree i+1 in the module from earlier stages,
y has degree i in X and dy equals the image of z.
To get generators we lift generators on the z side (kill slots), and
on the y side take cycles (z=0) generating modulo boundaries (hit slots).
All become cone boundaries by adding a slot s for each (z,y)
with d(s)=z and s mapping to y.

Accordingly, we check bijectivity of the cohomology map in two halves.
* Surjective if active at some stage, with enough hits.
* Injective if the preceding degree is active often enough:
  for any finite set of slots in our degree, there's some such
  stage after those slots were attached.
  (No need for enough hits in preceding degree.)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Layers.Tests
open BSDSpec.Laurent.Layers.Unwire
open HomologicalComplex Function

universe u v
variable {J : Type u} [Category.{0} J] {R : Type} [CommRing R]

namespace Schedule

variable (S : Schedule J R) (X : Chain J R)
  {k : ℕ} {i : ℤ} {a : J}

abbrev Pair (i : ℤ) (a : J) := T S.P (i+1) a × T X i a

abbrev Table := (s : S.Slots) → S.Pair X s.i s.a

variable {X}

def boundary (e : S.Table X) : C S.P S.P 1 :=
  S.B.assign (fun s => (e s).1)

def augment (e : S.Table X) : C S.P X 0 :=
  S.B.assign0 (fun s => (e s).2)

lemma boundary_gen (e : S.Table X) (s : S.Slots) :
    dd (S.boundary e) _ (S.B.gen s) = (e s).1 :=
  S.B.ev_assign (n:=1) (fun s => (e s).1) s

lemma augment_gen (e : S.Table X) (s : S.Slots) :
    val (S.augment e) _ (S.B.gen s) = (e s).2 :=
  S.B.val_assign0 (fun s => (e s).2) s

/-- The stage-k cone cycles depend only on entries at earlier stages. -/
def cycles (e : S.Table X) (k : ℕ) (i : ℤ) (a : J) :
    Submodule R (S.Pair X i a) where
  carrier := {p | p.1 ∈ S.B.span (S.low k) (i+1) a ∧
    dd (S.boundary e) _ p.1 = 0 ∧
    δ X i (i+1) p.2 = val (S.augment e) _ p.1}
  zero_mem' := ⟨zero_mem _, map_zero _, (map_zero _).trans (map_zero _).symm⟩
  add_mem' h k := ⟨add_mem h.1 k.1, by
    simp [h.2.1,k.2.1,h.2.2,k.2.2]⟩
  smul_mem' r _ h := ⟨Submodule.smul_mem _ r h.1, by simp [h.2.1,h.2.2]⟩

lemma cycles_le (e f : S.Table X) (h : ∀ s ∈ S.low k, e s = f s) :
    S.cycles e k i a ≤ S.cycles f k i a := by
  rintro p ⟨hp,hz,hy⟩
  have hs := S.B.mem_span.mp hp
  refine ⟨hp, Eq.trans ?_ hz, hy.trans ?_⟩
  all_goals refine S.B.agree_v ?_ hs _
  · intro s hs; simp [boundary,h s hs]
  · intro s hs; simp [augment,Cells.assign0,h s hs]

lemma lifts {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (U : Submodule R M) (p : M →ₗ[R] N) (ι : Type*) :
    ∃ g : ι → M, (∀ t, g t ∈ U) ∧
      (Generates (U.map p) ι →
        ∀ V : Submodule R N, (∀ t, p (g t) ∈ V) → U.map p ≤ V) := by
  by_cases h : Generates (U.map p) ι
  · obtain ⟨z,hz,hz'⟩ := h
    choose g hg hg' using hz
    exact ⟨g,hg,fun _ V hv => hz' V fun t => hg' t ▸ hv t⟩
  · exact ⟨fun _ => 0, fun _ => zero_mem _, fun k => (h k).elim⟩

variable (X)
abbrev Hc (i : ℤ) (a : J) : Type := (X.obj a).homology i

def Enough (i : ℤ) (a : J) : Prop :=
  Generates (⊤ : Submodule R (Hc X i a)) (Indices.{u} (S.hits i a))

lemma hit (k : ℕ) (i : ℤ) (a : J) :
    ∃ (g : S.Hit k i a → T X i a)
      (hg : ∀ t, δ X i (i+1) (g t) = 0),
      S.active k i → S.Enough X i a →
      ∀ V : Submodule R (Hc X i a),
        (∀ t, (X.obj a).cls i _ (hg t) ∈ V) → ⊤ ≤ V := by
  classical
  by_cases h : S.active k i ∧ S.Enough X i a
  · have : Generates (⊤ : Submodule R (Hc X i a)) (S.Hit k i a) := by
      rw [Hit, _root_.ite_eq_left h.1]; exact h.2
    obtain ⟨z,_,hz⟩ := this
    choose g hg hg' using (fun t => (X.obj a).exists_cls i (z t))
    exact ⟨g,hg,fun _ _ V hv => hz V fun t => hg' t ▸ hv t⟩
  · exact ⟨fun _ => 0, fun _ => map_zero _, fun x y => (h ⟨x,y⟩).elim⟩

variable {X}

lemma fixed {A : Type*} {B : A → Type*} (r : A → ℕ) (start : ∀ s, B s)
    (T : (∀ s, B s) → (∀ s, B s))
    (h : ∀ s x y, (∀ t, r t < r s → x t = y t) → T x s = T y s) :
    ∃ x, ∀ s, x s = T x s := by
  have conv (n : ℕ) (x y : ∀ s, B s) : ∀ s, r s < n → T^[n] x s = T^[n] y s := by
    induction n with
    | zero => intros; contradiction
    | succ n ih =>
      rw [iterate_succ']
      exact fun s hs => h s _ _ fun t ht => ih t (by omega)
  refine ⟨fun s => T^[(r s).succ] start s, fun s => ?_⟩
  dsimp only
  rw [iterate_succ']
  refine h s _ _ fun t ht => ?_
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le ht
  rw [hk, iterate_add]
  exact conv _ _ _ t (Nat.lt_succ_self _)

abbrev slot (t : S.Key k i a) : S.Slots := ⟨i,a,⟨k,t⟩⟩

structure Sound (e : S.Table X) : Prop where
  cycle (s) : e s ∈ S.cycles e (S.rank s) s.i s.a
  kills (k : ℕ) (i : ℤ) (a : J) : S.active k i →
    ∀ V : Submodule R (T S.P (i+1) a),
      (∀ t : S.Key k i a, (e (S.slot t)).1 ∈ V) →
      (S.cycles e k i a).map (LinearMap.fst ..) ≤ V
  hits (k : ℕ) (i : ℤ) (a : J) : S.active k i → S.Enough X i a →
    ∀ V : Submodule R (Hc X i a),
      (∀ (t : S.Key k i a) y, e (S.slot t) = (0,y) → ∀ h, (X.obj a).cls i y h ∈ V) →
      ⊤ ≤ V

lemma sound : ∃ e : S.Table X, S.Sound e := by
  choose g hg hg' using fun k i a => S.hit X k i a
  choose z hz hz' using fun k i a (U : Submodule R (S.Pair X i a)) =>
    lifts U (LinearMap.fst ..) (S.Kill k i a)
  let step (e : S.Table X) (k i a) (t : S.Key k i a) : S.Pair X i a :=
    t.elim (fun j => (0, g k i a j)) (z k i a (S.cycles e k i a))
  obtain ⟨e,he⟩ := fixed S.rank (fun _ => 0) (fun e s => step e _ _ _ s.key.2) (by
    intro s x y h
    have eq := le_antisymm (S.cycles_le (i:=s.i) (a:=s.a) x y h)
      (S.cycles_le y x fun t ht => (h t ht).symm)
    unfold step; rw [eq])
  refine ⟨e,?_,?_,?_⟩
  · rintro ⟨i,a,⟨k,t|t⟩⟩
    · rw [he]
      exact ⟨zero_mem _, map_zero _, (hg k i a t).trans (map_zero _).symm⟩
    · rw [he]; exact hz _ _ _ _ t
  · intro k i a h V hv
    refine hz' k i a _ (S.capacity h _ ?_) V (fun t => ?_)
    · rintro _ ⟨p,hp,rfl⟩
      exact hp.1
    · have := hv (.inr t)
      rw [he] at this; exact this
  · intro k i a h fits V hv
    refine hg' k i a h fits V fun t => hv (.inl t) _ ?_ _
    rw [he]; rfl

/-! Apply the attachment table. -/

variable {S} {e : S.Table X}

lemma Sound.square (h : S.Sound e) : SquareZero (S.boundary e) := by
  refine S.B.square _ (fun s => ?_)
  rw [boundary, Cells.ev_assign]
  exact (h.cycle s).2.1

variable (d : Differential S.P)

lemma Sound.apply (h : S.Sound e) (hd : d.val = S.boundary e) :
    (d.cells S.B).Semifree ∧
      ∃ f : d.obj ⟶ X, ∀ i a (x : T S.P i a), ap f i x = val (S.augment e) i x := by
  have dgen (s : S.Slots) :
      δ d.obj _ (s.i+1) (S.B.gen s) = (e s).1 := by
    rw [d.δ_eq,hd,S.boundary_gen]
  constructor
  · refine ⟨S.rank, fun s t ht => ?_⟩
    change t ∈ S.B.supp (δ d.obj _ _ (S.B.gen s)) at ht
    rw [dgen] at ht
    exact S.B.mem_span.mp (h.cycle s).1 ht
  · refine (d.cells S.B).exists_map (S.augment e) (fun s => ?_)
    change δ X _ (s.i+1) (val (S.augment e) _ (S.B.gen s)) =
      val (S.augment e) _ (δ d.obj _ _ (S.B.gen s))
    rw [dgen,S.augment_gen]
    exact (h.cycle s).2.2

variable (h : S.Sound e) (hd : d.val = S.boundary e)
  (f : d.obj ⟶ X)
  (hf : ∀ i a (x : T S.P i a), ap f i x = val (S.augment e) i x)
include h hd hf

lemma onto (hk : S.active k i) (fits : S.Enough X i a) :
    Surjective (homologyMap (f.app a) i) := by
  intro w
  refine h.hits k i a hk fits (LinearMap.range (homologyMap (f.app a) i).hom) ?_ (x:=w) trivial
  intro t y ht hy
  let x : T d.obj i a := S.B.gen (S.slot t)
  have hx : δ d.obj i (i+1) x = 0 := by
    rw [d.δ_eq,hd]
    exact (S.boundary_gen e (S.slot t)).trans (congrArg Prod.fst ht)
  have eq : ap f i x = y := (hf i a x).trans
    ((S.augment_gen e (S.slot t)).trans (congrArg Prod.snd ht))
  refine ⟨(d.obj.obj a).cls i x hx, ?_⟩
  exact (CochainComplex.homologyMap_cls (f.app a) i x hx).trans
    ((X.obj a).cls_congr i eq)

def Frequent (S : Schedule J R) (i : ℤ) : Prop :=
  ∀ I : Set S.Slots, I.Finite → (∀ s ∈ I, s.i = i+1) →
    ∃ k, S.active k i ∧ I ⊆ S.low k

lemma one_to_one (freq : S.Frequent i) :
    Injective (homologyMap (f.app a) (i+1)) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  obtain ⟨x,hx,rfl⟩ := (d.obj.obj a).exists_cls _ w
  rw [CochainComplex.homologyMap_cls, (X.obj a).cls_eq_zero_iff' _ i rfl] at hw
  rw [(d.obj.obj a).cls_eq_zero_iff' _ i rfl]
  obtain ⟨y,hy⟩ := hw
  obtain ⟨k,hk,hkx⟩ := freq (S.B.supp x) (S.B.finite_supp x) (fun s => S.B.degree)
  have cp : (x,y) ∈ S.cycles e k i a :=
    ⟨S.B.mem_span.mpr hkx, (by dsimp; rw [← hd, ← d.δ_eq]; exact hx), hy.trans (hf _ _ _)⟩
  refine h.kills k i a hk (LinearMap.range (δ d.obj i (i+1))) ?_ ⟨_,cp,rfl⟩
  intro t
  exact ⟨S.B.gen (S.slot t), by erw [d.δ_eq,hd]; exact S.boundary_gen e (S.slot t)⟩

omit h hd hf

theorem attach (S : Schedule J R) (X : Chain J R) :
    ∃ d : Differential S.P, (d.cells S.B).Semifree ∧
      ∃ f : d.obj ⟶ X, ∀ i a, (∃ k, S.active k i) →
        S.Enough X i a → S.Frequent (i-1) →
          Bijective (homologyMap (f.app a) i) := by
  obtain ⟨e,h⟩ := S.sound (X := X)
  obtain ⟨d,hd⟩ : ∃ d : Differential S.P, d.val = S.boundary e := ⟨⟨_,h.square⟩,rfl⟩
  obtain ⟨free,f,hf⟩ := h.apply d hd
  refine ⟨d,free,f,?_⟩
  rintro i a ⟨k,hk⟩ fits freq
  refine ⟨?_,onto d h hd f hf hk fits⟩
  rw [← sub_add_cancel i 1]
  exact one_to_one d h hd f hf freq

end Schedule

theorem resolution {X : Chain J R} (fin : ∀ a i, Module.Finite R ((X.obj a).homology i))
    (past : ∀ a : J, Finite {b : J // Nonempty (b ⟶ a)}) :
    ∃ (P : Chain J R) (B : Cells P), B.Semifree ∧ ∃ f : P ⟶ X, QE f := by
  have room (i a) :
      ∃ n, Generates (⊤ : Submodule R (Schedule.Hc X i a)) (Indices.{u} n) := by
    obtain ⟨n,v,h⟩ := Module.Finite.exists_fin (R := R) (M := (X.obj a).homology i)
    refine ⟨n, fun k => v k.down, fun _ => trivial, fun V hv => ?_⟩
    rw [← h, Submodule.span_le]
    rintro _ ⟨k,rfl⟩
    exact hv ⟨k⟩
  choose hits enoughSlots using room
  let S : Schedule J R := ⟨fun k i => i.natAbs ≤ k, hits, past⟩
  have freq (i) : S.Frequent i := by
    intro I hI _
    obtain ⟨n,hn⟩ := (hI.image S.rank).bddAbove
    exact ⟨max i.natAbs (n+1), le_max_left .., fun s hs =>
      lt_of_le_of_lt (hn ⟨s,hs,rfl⟩) (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right ..))⟩
  obtain ⟨d,free,f,hf⟩ := S.attach X
  refine ⟨_,_,free,f,fun a => ?_⟩
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  exact hf i a ⟨i.natAbs,le_rfl⟩ (enoughSlots i a) (freq _)

end BSD.P3.Layers.Tests

end OAI.NumberTheory.BirchSwinnertonDyer
