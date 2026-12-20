module
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbLES
import OAI.NumberTheory.Transcendence.Geo.Topos.AbQuot
import OAI.NumberTheory.Transcendence.Geo.TopSite.Compute
import OAI.NumberTheory.Transcendence.Geo.TopSite.Partition

/-!
# Grothendieck vanishing

Sheaf cohomology on a noetherian scheme vanishes above the dimension;
more generally a bound on the heights of points in the support suffices
(height = dimension of closure).

We give the skyscraper proof directly. For a sheaf supported in heights
≤ d, map into the sum of its skyscrapers at points of height d. Sections
have finite support on this stratum by noetherianity. This flabby sheaf is
a subsheaf of the product of all skyscrapers, cut out locally by functions
supported at finitely many points, all at height d.
-/

noncomputable section

open _root_.AlgebraicGeometry TopologicalSpace Filter Topology Function Set

namespace OAI.NumberTheory.Transcendence.AbSh
universe u

namespace Layer

open Site

variable {X : Scheme.{0}}
variable (A : AbSh.{0,u} (TopSite X)) (d : ℕ)

abbrev Low : Prop := ∀ x : X, d < Order.height x → Subsingleton (A.stalk x)

lemma unique {x y : X} (hx : d ≤ Order.height x) (hy : Order.height y ≤ d) (h : x ≤ y) :
    x = y := by
  by_contra ne
  have lt : x < y := lt_of_le_not_ge h fun he => ne (((show x ⤳ y from he).antisymm h).eq)
  have : (d : ℕ∞) + 1 ≤ d :=
    ((add_le_add hx le_rfl).trans (Order.height_add_one_le lt)).trans hy
  simp [ENat.add_one_le_iff] at this

lemma finite_support [NoetherianSpace X] (h : Low A d)
    {U : Set X} (ho : IsOpen U) {s : A.D0} (hs : A.sheets.RegOn U s) :
    ({x ∈ U | Order.height x = d ∧ s x ≠ 0}).Finite := by
  let V : Set X := {x ∈ U | s x = 0}
  have ho' : IsOpen V := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    exact (show ∀ᶠ y in 𝓝 x, y ∈ U from ho.mem_nhds hx.1).and
      ((hs hx.1).eventuallyEq (A.sheets.regAt_zero x) hx.2)
  -- As in the seed Proj.Normalization finite_generics
  obtain ⟨S, hS, hc, hi, he⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible ho'.isClosed_compl
  let g (i : S) := (hi _ i.property).genericPoint
  have := hS.to_subtype
  apply (Set.finite_range g).subset
  rintro x ⟨hx, hx', hn⟩
  have : x ∈ Vᶜ := fun e => hn e.2
  obtain ⟨T, hT, hTx⟩ := show x ∈ ⋃₀ S from he ▸ this
  let y := g ⟨T, hT⟩
  have hy : IsGenericPoint y T := (hi T hT).isGenericPoint_genericPoint (hc T hT)
  have hy' : y ∈ Vᶜ := he.symm ▸ (show y ∈ ⋃₀ S from ⟨T,hT,hy.mem⟩)
  have hs := hy.specializes hTx
  refine ⟨⟨T,hT⟩,(unique d hx'.ge (le_of_not_gt fun hh => ?_) (show x ≤ y from hs)).symm⟩
  exact hy' ⟨hs.mem_open ho hx, (h y hh).elim ..⟩

def Tiny (s : A.D0) : Prop :=
  ({x : X | s x ≠ 0}).Finite ∧ ∀ x : X, s x ≠ 0 → Order.height x = d

def subgroup (x : X) : AddSubgroup (A.sky.stalk x) where
  carrier := {z | ∃ s, Tiny A d s ∧ G.global s x = z}
  zero_mem' := ⟨0, by simp [Tiny], G.global_zero⟩
  neg_mem' := by
    rintro _ ⟨s,h,rfl⟩
    exact ⟨-s, by simpa [Tiny] using h, G.global_neg ..⟩
  add_mem' := by
    rintro _ _ ⟨s,h,rfl⟩ ⟨t,k,rfl⟩
    have hh (y : X) : (s+t) y ≠ 0 → s y ≠ 0 ∨ t y ≠ 0 := by
      contrapose!; simp +contextual
    exact ⟨s+t, ⟨(h.1.union k.1).subset (fun _ => hh _), fun y hy =>
      (hh y hy).elim (h.2 _) (k.2 _)⟩, G.global_add ..⟩

lemma opened : A.sky.IsOpenSub (subgroup A d) := by
  rintro U s hs x z ⟨t,ht,he⟩
  obtain ⟨V,w,i,hi,h⟩ := A.sky.sheets.local_eq ((G.sheets_global t) U) hs z he
  exact ⟨V,w,i,hi,fun y v => ⟨t,ht,h y v⟩⟩

abbrev layer := A.sky.sub _ (opened A d)

def ev (x : X) : (layer A d).stalk x →+ A.stalk x :=
  G.extractAddHom.comp (subgroup A d x).subtype

def spread {s : A.D0} (h : Tiny A d s) : (layer A d).D0 :=
  fun x => ⟨G.global s x, s,h,rfl⟩

lemma spread_global {s : A.D0} (h : Tiny A d s) :
    (layer A d).sheets.Global (spread A d h) :=
  G.sheets_global s

lemma ev_spread {s : A.D0} (h : Tiny A d s) (x : X) :
    ev A d x (spread A d h x) = s x := G.extract_global s x

lemma rep {x : X} (v : (layer A d).stalk x) :
    ∃ s, ∃ h : Tiny A d s, spread A d h x = v :=
  let ⟨s,h,e⟩ := (show _ ∈ subgroup A d x from v.property)
  ⟨s,h,Subtype.ext e⟩

lemma height_eq {x : X} {v : (layer A d).stalk x} (hne : ev A d x v ≠ 0) :
    Order.height x = d := by
  obtain ⟨s,h,rfl⟩ := rep A d v
  rw [ev_spread] at hne
  exact h.2 x hne

lemma ev_inj {x : X} (hx : d ≤ Order.height x) : Injective (ev A d x) := by
  rw [injective_iff_map_eq_zero]
  intro v he
  obtain ⟨s,h,rfl⟩ := rep A d v
  rw [ev_spread] at he
  refine Subtype.ext ?_
  suffices hn : ∀ᶠ y in 𝓝 x, s y = 0 from (G.top_global_eq.mpr hn).trans G.global_zero
  have hn : ∀ᶠ y in 𝓝 x, ∀ z ∈ {z : X | s z ≠ 0}, y ∈ (closure {z})ᶜ := by
    refine h.1.eventually_all.mpr fun z hz => isClosed_closure.isOpen_compl.mem_nhds ?_
    intro hcl
    have heq := unique d hx (h.2 z hz).le (specializes_iff_mem_closure.mpr hcl)
    subst z; exact hz he
  exact hn.mono fun y hy => not_not.mp fun hz => hy y hz (subset_closure (mem_singleton y))

lemma low : Low (layer A d) d := by
  intro x hx
  refine subsingleton_of_forall_eq 0 fun v => ev_inj A d hx.le ?_
  rw [map_zero]
  exact not_not.mp fun hn => hx.ne (height_eq A d hn).symm

variable [NoetherianSpace X]

lemma pack (h : Low A d) {B : AbSh.{0,u} (TopSite X)}
    (f : ∀ x : X, A.stalk x →+ B.stalk x)
    {U : Set X} (ho : IsOpen U) {s : A.D0} (hs : A.sheets.RegOn U s) :
    ∃ t : B.D0, Tiny B d t ∧ ∀ x : X, x ∈ U →
      t x = if Order.height x = d then f x (s x) else 0 := by
  classical
  let t : B.D0 := fun (x : X) => if x ∈ U ∧ Order.height x = d then f x (s x) else 0
  have hsub : {x : X | t x ≠ 0} ⊆ {x ∈ U | Order.height x = d ∧ s x ≠ 0} := by
    intro x hx
    have hxu : x ∈ U ∧ Order.height x = d := not_not.mp fun hn => hx (ite_eq_right hn)
    exact ⟨hxu.1,hxu.2,fun he => hx (by simp [t, he])⟩
  exact ⟨t, ⟨(finite_support A d h ho hs).subset hsub, fun _ hx => (hsub hx).2.1⟩,
    fun x hx => by simp [t,hx]⟩

lemma flabby : (layer A d).sheets.Flabby := by
  apply Sheets.flabby_of_regOn
  intro U ho s hs
  obtain ⟨t,h,ht⟩ := pack _ _ (low A d) (ev A d) ho hs
  refine ⟨spread A d h, spread_global A d h, fun x hx => ?_⟩
  obtain ⟨r,k,e⟩ := rep A d (s x)
  have he := ((spread_global A d k).regAt x).eventuallyEq (hs hx) e
  rw [← e]
  refine Subtype.ext (G.top_global_eq.mpr ?_)
  filter_upwards [he, ho.mem_nhds hx] with y hy hy'
  rw [ht y hy', ← hy, ev_spread]
  split
  · rfl
  · rename_i hn
    exact (not_not.mp (fun hb => hn (k.2 y hb))).symm

def proj (x : X) : A.stalk x →+ A.stalk x :=
  if Order.height x = d then .id _ else 0

def toSky : A.Hom A.sky :=
  let p : A.sky.Hom A.sky := ⟨fun _ => G.mapAddHom (proj A d), G.sheets_map _⟩
  p.comp A.coact

def toLayer (h : Low A d) : A.Hom (layer A d) :=
  (toSky A d).liftSub (opened A d) (by
    intro x a
    obtain ⟨s,⟨U,hx,hs⟩,rfl⟩ := A.sheets.exists_regAt a
    obtain ⟨t,ht,e⟩ := pack A d h (fun _ => .id _) U.isOpen hs.regOn
    refine ⟨t,ht,?_⟩
    have he : A.sheets.coact x (s x) = G.global s x :=
      (A.sheets.coact_good hs ⟨hx⟩).trans (G.global_eq_germ s _).symm
    change _ = G.map (A := fun y => A.stalk y) (B := fun y => A.stalk y)
      (fun y => proj A d y) (A.sheets.coact x (s x))
    rw [he, G.map_global, G.top_global_eq]
    filter_upwards [TopSite.eventually_mem hx] with y hy
    rw [e y hy]
    unfold proj; split <;> rfl)

lemma bijective (h : Low A d) (x : X) (hx : d ≤ Order.height x) :
    Bijective ((toLayer A d h).app x) := by
  have left : LeftInverse (ev A d x) ((toLayer A d h).app x) := by
    intro a
    change (G.map (A := fun y => A.stalk y) (B := fun y => A.stalk y)
      (fun y => proj A d y) (A.sheets.coact x a)).extract = a
    rw [G.extract_map, A.sheets.extract_coact, proj]
    split
    · rfl
    · rename_i hn
      exact (h x (lt_of_le_of_ne hx (Ne.symm hn))).elim ..
  exact ⟨left.injective, fun v => ⟨_,ev_inj A d hx (left (ev A d x v))⟩⟩

end Layer

lemma flabby_acyclic {X : Type} [TopologicalSpace X]
    {A : AbSh (TopSite X)} (h : A.sheets.Flabby) : A.Acyclic := by
  have hf : (A.single 0).Flabby := by
    intro i
    by_cases he : i = 0
    · subst i
      exact fun _ ho => (h ho).retract (single.val 0 A 0).map (single.mk 0 A).map
        (fun _ _ => rfl)
    · apply Sheets.flabby_of_regOn
      exact fun _ _ _ _ => ⟨0, Sheets.global_zero _, fun x _ =>
        ((A.asSingle 0).off x i he).elim ..⟩
  exact ((A.asSingle 0).acyclicOn_iff_qiso _).mpr
    (hf.qiso_intoRsections (single.boundedBelow ..))

open Layer

variable {X : Scheme.{0}} [NoetherianSpace X]

/-- Cohomology vanishes above the dimensions of points in the support. -/
public theorem vanishing_of_support (A : AbSh.{0,u} (TopSite X)) (n : ℕ)
    (h : ∀ x : X, n ≤ Order.height x → Subsingleton (A.stalk x))
    (i : ℤ) (hi : n ≤ i) : Subsingleton (A.H i) := by
  induction n generalizing A i with
  | zero =>
    have hid : Hom.id A = 0 := by ext x; exact (h x (by simp)).elim ..
    have he : AddMonoidHom.id (A.H i) = 0 := by rw [← Hom.id_H, hid, Hom.zero_H]
    exact subsingleton_of_forall_eq _ (fun v => DFunLike.congr_fun he v)
  | succ d ih =>
    have low : Low A d := fun x hx =>
      h x (by rwa [Nat.cast_succ, ENat.add_one_le_iff (by simp)])
    let f := toLayer A d low
    have hf (x : X) (hx : d ≤ Order.height x) : Bijective (f.app x) := bijective A d low x hx

    -- Cokernel is supported in lower strata. Hence the image has
    -- vanishing H^i by the LES and flabbiness of layer.
    have cok : Subsingleton (f.cokernel.H (i-1)) := by
      refine ih f.cokernel (fun x hx => subsingleton_of_forall_eq 0 ?_) (i-1) (by omega)
      intro v
      obtain ⟨z,rfl⟩ := f.cokernelπ_surjective x v
      exact (f.cokernelπ_exact x z).mpr ((hf x hx).surjective z)
    have s : ShortExact f.rangeι f.cokernelπ :=
      ⟨f.rangeι_injective, (layer A d).mkQ_exact _ _, f.cokernelπ_surjective⟩
    have im : Subsingleton (f.range.H i) :=
      have : Subsingleton ((layer A d).H i) := flabby_acyclic (flabby A d) i (by omega)
      (Cx.inj_of_exact_zero (s.les.left (sub_add_cancel i 1)) cok).subsingleton

    -- Recover A; kernel is again lower-dimensional.
    have ker : Subsingleton (f.toRange.kernel.H i) := by
      refine ih f.toRange.kernel (fun x hx => subsingleton_of_forall_eq 0 ?_) i (by omega)
      rintro ⟨v,hv⟩
      have e : f.toRange.app x v = 0 := hv
      suffices v = 0 from Subtype.ext this
      apply (hf x hx).injective
      rw [map_zero]
      exact congrArg Subtype.val e
    have t := f.toRange.shortExact_kernelι f.toRange_surjective
    exact (Cx.inj_of_exact_zero (t.les.mid i) ker).subsingleton

public theorem vanishing_of_dim (A : AbSh.{0,u} (TopSite X)) {d : ℕ}
    (h : Order.krullDim X ≤ d) {i : ℤ} (hi : d < i) : Subsingleton (A.H i) := by
  refine A.vanishing_of_support (d+1) (fun x hx => False.elim ?_) i (by omega)
  have : (↑(d+1 : ℕ) : ℕ∞) ≤ d :=
    hx.trans (WithBot.coe_le_coe.mp ((Order.height_le_krullDim x).trans h))
  exact (show (d : ℕ∞) < ↑(d+1 : ℕ) by exact_mod_cast d.lt_succ_self).not_ge this

end OAI.NumberTheory.Transcendence.AbSh
