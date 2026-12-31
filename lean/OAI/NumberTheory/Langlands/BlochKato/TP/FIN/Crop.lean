module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Turning
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Coupon

/-!
Crop: restriction along covering cuts, in particular insertion
or reduction of a cut.

A pair of crops detects fog up to a fixed fee if the denominators
on every window have the coupon property against that fee (charged
at the root).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Function Studio Local CMP
open scoped Tower

lemma two_vanish {R : Type} [Ring R] {X A B C : Tower R}
    (a : X ⟶t A) (b : X ⟶t B) (c : X ⟶t C)
    (h : ∀ m x, a.f m x = 0 → b.f m x = 0 → c.f m x = 0)
    {p : ℕ} {x} (ha : a.L p x = 0) (hb : b.L p x = 0) : c.L p x = 0 := by
  obtain ⟨y,rfl⟩ := (a.L_ker_exact p x).mp ha
  rw [←LinearMap.comp_apply, ←Tower.Hom.comp_L] at hb ⊢
  exact Tower.vanish_on_L (b.comp a.ker.incl) _ (fun m z hz => h m z.1 z.2 hz) hb

variable {K R : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [Ring R]
namespace Node
variable {N : Node K R} {d e : Holes} {x p : ℕ} {u : Tuner}

/-- Fog shifts exactly on width raises. -/
lemma Handle.fog_up {T} (h : N.Handle p T) (i : e ≤ d)
    {s} (hs : 0 ≤ s) (v : (N.root d u).L p) :
    (N.rise i u).L p v ∈ N.deep p e u (s+(d u.v-e u.v)) ↔ v ∈ N.deep p d u s := by
  classical
  let f := d + Finsupp.single u.v s
  have j : d ≤ f := le_add_of_nonneg_right (Finsupp.single_nonneg.mpr hs)
  have k : f u.v = d u.v + s := by simp [f]

  unfold deep rise
  rw [h.fog_eq_up u (i.trans j) (show f u.v - e u.v = s+_ by rw [k]; ring),
    h.fog_eq_up u j (show _ = s by rw [k]; ring),
    ←up_trans N j i, Beam.tail_comp, Tower.Hom.comp_L]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_, ((N.rise i u).L_injective p (h.tail_inj i u)) hx⟩
  · rintro ⟨x,rfl⟩; exact ⟨x,rfl⟩

abbrev atCut (N : Node K R) (L) := { N with cuts := L }

def Crop (N : Node K R) (L : Set (Paint K)) : Prop := ∀ m, (N.W.F m).Covers N.cuts L

variable {L L' : Set (Paint K)}

lemma crop_subset (i : N.cuts ⊆ L) : N.Crop L :=
  fun _ => Fabric.covers_subset _ i

namespace Crop
variable (c : N.Crop L)

def beam (c : N.Crop L) (d) : Beam N d (N.atCut L) d where
  slot := N.W.to (fun m => (c m).to _)
  cap _ _ := N.W.capMap (fun m => (c m).capTo _ _)
  eval u x := by
    ext m v
    exact ((c m).capTo [u.trig K x] _).map_slot ((c m).to _) v
  window u x t ht m v w e :=
    let at_v := ((c m).capTo [u.trig K x] (N.twist d)).eval_map
      ht ht (((c m).panes _ t).to _)
    (at_v v).trans ((congrArg _ e).trans (at_v w).symm)


lemma fits (d e) : (c.beam d).Fits (c.beam e) := by
  intro i _
  apply Beam.ext
  ext m v
  exact ((c m).to (N.twist d)).diamond ((N.W.F m).to_up L (N.anti i))
    ((N.W.F m).to_up N.cuts (N.anti i)) ((c m).to _) v

abbrev shear (c : N.Crop L) (p : ℕ) (d u) :=
  ((c.beam d).tail u N.x).L p

/-- Window coupon implies joint fog detection with fee loss. -/
lemma split (c : N.Crop L) (c' : N.Crop L')
    {T} (h : N.Handle p T)
    {s t} (hs : 0 ≤ s) (f : Holes) (hf : 0 ≤ f) (fee : s + f u.v ≤ t)
    (coupon : ∀ m, ∃ B, Coupon (N.W.F m)
      (N.panes u N.x (duration u t))
      (Local.panes [u.trig K N.x] L (duration u t))
      (Local.panes [u.trig K N.x] L' (duration u t))
      B (drip K N.x f))
    {v} (hc : c.shear p d u v ∈ (N.atCut L).deep p d u t)
    (hc' : c'.shear p d u v ∈ (N.atCut L').deep p d u t) :
    v ∈ N.deep p d u s := by
  let g := d-f
  have i : g ≤ d := sub_le_self _ hf
  apply (h.fog_up i hs v).mp
  have e : d u.v - g u.v = f u.v := sub_sub_cancel _ _
  rw [e]
  refine N.fog_anti p g u _ fee ?_

  unfold shear at hc hc'
  replace hc := LinearMap.mem_ker.mp hc
  replace hc' := LinearMap.mem_ker.mp hc'
  apply LinearMap.mem_ker.mpr
  rw [←LinearMap.comp_apply, ←Tower.Hom.comp_L] at hc hc' ⊢
  refine two_vanish _ _ _ ?_ hc hc'
  intro m z hcz hcz'
  let S := [u.trig K N.x]
  let F := N.W.F m
  let ht := dnonneg u t
  let K₀ := N.panes u N.x (duration u t)
  let y := (F.capEval S N.cuts (N.twist d) _ ht).f z.1
  have l := (((c m).capTo S (N.twist d)).eval_map
      ht ht (((c m).panes _ _).to _) z.1).symm.trans (congrArg Subtype.val hcz)
  have r := (((c' m).capTo S (N.twist d)).eval_map
      ht ht (((c' m).panes _ _).to _) z.1).symm.trans (congrArg Subtype.val hcz')
  obtain ⟨_,cp⟩ := coupon m
  have k := cp.detects _ _ y l r
  refine Subtype.ext ((F.capEval_up S N.cuts (N.anti i) _ ht z.1).trans ?_)
  have eq : N.twist g = N.twist d + drip K N.x f := by
    rw [twist_eq N g d, show g-d=-f by dsimp [g]; abel, map_neg, sub_neg_eq_add]
  have vanish (a : Paint K) (ea : a = N.twist d + drip K N.x f) (j : N.twist d ≤ a) : (F.up K₀ j).f y = 0 := by
    subst a; exact k
  exact vanish _ eq (N.anti i)


/-- A lossless crop: transmitted at all widths. -/
def Clear (c : N.Crop L) : Prop :=
  ∀ d u m, Bijective (((c.beam d).tail u N.x).f m)

namespace Clear
variable {c : N.Crop L} (cl : c.Clear)
include cl

lemma bij (p d u) : Bijective (c.shear p d u) :=
  Tower.Hom.L_bijective p _ (cl d u)

lemma iso {T U} (h : N.Handle p T) (h' : (N.atCut L).Handle p U) (d u) :
    ((N.root d u).gauge p).IsoBall (((N.atCut L).root d u).gauge p)
      (c.shear p d u) :=
  Tower.Hom.iso_L _ (h.tail_flat _ _ h.axis).budget
    (h'.tail_flat _ _ h'.axis).budget (fun m => (cl d u m).1)

lemma fog {T U} (h : N.Handle p T) (h' : (N.atCut L).Handle p U)
    {s} (hs : 0 ≤ s) (v) :
    c.shear p d u v ∈ (N.atCut L).deep p d u s ↔ v ∈ N.deep p d u s := by
  classical
  let f := d + Finsupp.single u.v s
  have i : d ≤ f := le_add_of_nonneg_right (Finsupp.single_nonneg.mpr hs)
  have k : f u.v - d u.v = s := by simp [f]
  refine ⟨fun hx => ?_, fun hx => (c.beam d).fog hx⟩
  unfold deep at hx ⊢
  rw [h'.fog_eq_up u i k] at hx
  rw [h.fog_eq_up u i k]
  obtain ⟨y,hy⟩ := hx

  obtain ⟨z,rfl⟩ := (cl.bij p f u).2 y
  refine ⟨z,(cl.bij p d u).1 (Eq.trans ?_ hy)⟩
  change (c.shear _ _ _) _ =
    (((N.atCut L).up i).tail u N.x).L p (c.shear _ _ _ z)
  unfold shear
  simp only [←LinearMap.comp_apply, ←Tower.Hom.comp_L, (c.fits f d).tail u N.x i i]

end Clear
end Crop
end Node

/-- Enhanced canopy: allows using further axes in J as
consume-once critical leaves. -/
structure Vital (W : Warp R (Paint K)) (p : ℕ) (J T : Finset ℕ) : Prop where
  flat : W.Flat p
  at_m (m) : ∃ t, Canopy (W.F m) t T ∧
    ∀ y ∈ J, y ∉ T → t.b y = 1 ∧ t.rug y = 0

namespace Vital
variable {W : Warp R (Paint K)} {p J T T'}

lemma mono (v : Vital W p J T) (i : T ⊆ T') : Vital W p J T' :=
  ⟨v.flat, fun m =>
    let ⟨t,c,q⟩ := v.at_m m
    ⟨t,c.mono i,fun y hy n => q y hy (mt (fun g => i g) n)⟩⟩

lemma green (v : Vital W p J T) : Green W p T :=
  ⟨v.flat, fun m => let ⟨t,c,_⟩ := v.at_m m; ⟨t,c⟩⟩


lemma clear {N : Node K R} (v : Vital N.W p J T) (h : N.Handle p T)
    {L} {x y} (hx : x ∈ T) (hy : y ∈ J) (ny : y ∉ T)
    {s : Seam K} (ms : s.mass = 1)
    (eq : L = insert (seam y x s) N.cuts)
    (tree : LoomTree (shortRoad K) (insert y T) L)
    (c : N.Crop L) : c.Clear := by
  have i : N.cuts ⊆ L := by rw [eq]; exact Set.subset_insert ..
  intro d u m
  obtain ⟨t,ct,fresh⟩ := v.at_m m
  obtain ⟨by',yr⟩ := fresh y hy ny
  exact ct.critical_cap h.tree ny hx yr (ms.trans by'.symm) (h.peg d)
    tree eq u h.axis i

end Vital

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
