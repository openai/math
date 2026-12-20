module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CutSub
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.PowFlatBasic

/-!
# Layers of a power-flat module

`hm : M.PowFlat s d`, `hs : L.Reg s`, `hi : i.IsHypersurface s`,
`hu : u.IsBC` realizing `N` as the restriction.

* `hm.shortExact_layer hs hi hu hk` gives for `k<d` the SES of
  `cutSub (s^(k+1))`, `cutSub (s^k)`, and layer `N(-k)`.
* `hm.tail_vanish`: if all layers in `[a,d)` have vanishing
  `H^q`, so does `cutSub (s^a)`. Therefore cohomology/section
  restriction to the thickness `a` cut is injective or surjective
  in the appropriate degree (`injective_tail_H` etc; for sections use
  `Map.injective_sections_of_H`, `Map.surjective_sections_of_H`).
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence
open _root_.AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.ModSh

lemma subsingleton_H_of_stalk {S : Site} {R : RingSh S} {M : ModSh R}
    (h : ∀ p, Subsingleton (M p)) (q : ℤ) : Subsingleton (M.H q) := by
  have e := (0 : M.Hom M).bijective_H
    (fun _ => ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩) q
  rw [Hom.zero_H] at e
  exact ⟨fun _ _ => e.injective rfl⟩

lemma Sub.subsingleton_H_bot {S : Site} {R : RingSh S} (M : ModSh R) (q : ℤ) :
    Subsingleton ((⊥ : M.Sub).mod.H q) := by
  apply subsingleton_H_of_stalk
  intro p
  change Subsingleton ((⊥ : M.Sub).stalk p)
  rw [Sub.bot_stalk]
  infer_instance

def Sub.topEquiv {S : Site} {R : RingSh S} (M : ModSh R) :
    (⊤ : M.Sub).mod.Equiv M :=
  Equiv.ofBijective (⊤ : M.Sub).subtype fun _ =>
    ⟨Subtype.val_injective, fun m => ⟨⟨m, by rw [top_stalk]; trivial⟩, rfl⟩⟩

namespace PowFlat

variable {X Y : Scheme.{0}} {M : X.Mod} {s : X.Raw} {L : X.Line}
  {i : Y ⟶ X} {N : Y.Mod} {d k : ℕ}
  (hm : M.PowFlat s d) (hs : L.Reg s) (hi : i.IsHypersurface s)

include hm

lemma cutSub_last : M.cutSub (s^d) = ⊥ := M.cutSub_eq_bot fun x => (hm x).nil

lemma exact_layer (hk : k < d) (x : X) (m : M x) (h : (s^k) x • m = 0) :
    ∃ n, s x • n = m := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt hk
  obtain ⟨z,e⟩ := (hm x (a := l+1) (b := k) (by omega) m).mp h
  exact ⟨s x ^ l • z, by rw [← mul_smul, ← pow_succ']; exact e⟩

variable {u : Map i.map𝒪 M N} (hu : u.IsBC)
include hs hi hu

lemma shortExact_layer (hk : k < d) :
    ∃ w : (M.cutSub (s^k)).mod.Hom ((N.twist (i.lineMap L ^ (-(k:ℤ)))).fwd i),
      ShortExact (Sub.inclusion (M.cutSub_pow_le s (Nat.le_succ k))) w := by
  let v : Map i.map𝒪 (M.twist (L ^ k)⁻¹) (N.twist (i.lineMap (L ^ k)⁻¹)) :=
    u.twist (L ^ k)⁻¹
  obtain ⟨w, _, hw⟩ := hi.shortExact_cutSub_layer hs (hs.pow k) (hm.exact_layer hk)
    (show v.IsBC from hu)
  rw [zpow_neg, zpow_natCast, ← map_pow, ← map_inv]
  refine ⟨w, ?_⟩
  suffices ∀ h : M.cutSub (s^(k+1)) ≤ M.cutSub (s^k), ShortExact (Sub.inclusion h) w from this _
  rw [pow_succ]
  exact fun _ => hw

lemma tail_vanish {a : ℕ} (had : a ≤ d) {q : ℤ}
    (h : ∀ k : ℕ, a ≤ k → k < d →
      Subsingleton ((N.twist (i.lineMap L ^ (-(k:ℤ)))).H q)) :
    Subsingleton ((M.cutSub (s^a)).mod.H q) := by
  have := hi.closed
  induction had using Nat.decreasingInduction with
  | self => rw [hm.cutSub_last]; exact Sub.subsingleton_H_bot ..
  | of_succ k hk ih =>
    obtain ⟨w, hw⟩ := hm.shortExact_layer hs hi hu hk
    have := h k le_rfl hk
    have ih' := ih (fun _ hle => h _ (by omega))
    exact ((bijective_counit_H_closed q).injective.comp
      (Cx.inj_of_exact_zero (hw.les.mid q) ih')).subsingleton

variable {Z : Scheme.{0}} {j : Z ⟶ X} {P : Z.Mod} {v : Map j.map𝒪 M P} {a : ℕ}

lemma injective_tail_H (had : a ≤ d) (hj : j.IsHypersurface (s^a)) (hv : v.IsBC) {q : ℤ}
    (h : ∀ k : ℕ, a ≤ k → k < d →
      Subsingleton ((N.twist (i.lineMap L ^ (-(k:ℤ)))).H q)) :
    Function.Injective (v.H q) := by
  have := hj.closed
  exact (hj.shortExact_cutSub hv).injective_closed_H q (hm.tail_vanish hs hi hu had h)

lemma surjective_tail_H (had : a ≤ d) (hj : j.IsHypersurface (s^a)) (hv : v.IsBC) {q : ℤ}
    (h : ∀ k : ℕ, a ≤ k → k < d →
      Subsingleton ((N.twist (i.lineMap L ^ (-(k:ℤ)))).H (q+1))) :
    Function.Surjective (v.H q) := by
  have := hj.closed
  exact (hj.shortExact_cutSub hv).surjective_closed_H q (hm.tail_vanish hs hi hu had h)

end PowFlat

end OAI.NumberTheory.Transcendence.ModSh

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{0}} {s t : X.Raw}

lemma Hom.IsHypersurface.congr {i : Y ⟶ X} (hi : i.IsHypersurface s) (e : s = t) :
    i.IsHypersurface t := e ▸ hi

lemma thickIncl_lineMap (s : X.Raw) {a d : ℕ} (ha : a ≤ d) (L : X.Line) :
    (X.thickIncl s ha).lineMap ((X.thickι s d).lineMap L) = (X.thickι s a).lineMap L := by
  rw [← MonoidHom.comp_apply, ← Hom.comp_lineMap, thickIncl_ι]

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.LineBundle.Reg

variable {X : Scheme.{0}} {s : X.Raw} {L : X.Line} {a d : ℕ}

lemma thick_one (hs : L.Reg s) : (X.thickι s 1).IsHypersurface s :=
  (hs.thick 1).congr (pow_one _)

lemma thickIncl_pow (hs : L.Reg s) (ha : a ≤ d) :
    (X.thickIncl s ha).IsHypersurface ((X.thickι s d).rawMap s ^ a) :=
  (hs.thickIncl ha).congr (map_pow ..)

lemma thickIncl_one (hs : L.Reg s) (h : 1 ≤ d) :
    (X.thickIncl s h).IsHypersurface ((X.thickι s d).rawMap s) :=
  (hs.thickIncl_pow h).congr (pow_one _)

end OAI.NumberTheory.Transcendence.LineBundle.Reg
