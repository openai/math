module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Shift
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Spine.Ship
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.PlayChord

/-!
# Locality

The root-place transport criterion works on any sufficiently monochrome
seam. Thus shadedness pushes along Laurent restriction even when the
root changes.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

namespace Spine

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {S : Stage K} (J : Spine S)
  [HaveSpray] (r : Pixel.ReceiptAPI K)
  (w : ∀ M, (S.F M).BasicWeft)
variable {M : Coef} {X Y : Test} {g : Labels}
variable {v : VPlace} {U V : Set PinPoint} {p q : Pin}

include r w

lemma ship_color (l : X ≤ Y) (ne : Y.root ≠ X.root)
    (c : Checkers v U p) (k : Checkers v V q)
    (go : ∀ σ ∈ X.tint Y.root, ∀ x ∈ V, x.rational = v → σ • x ∈ U) :
    J.dark M Y v U ≤ (J.dark M X v V).comap ((J.thin M l).loc v) := by
  apply J.ship_dark l c k
  intro u n
  let a := X.edge K Y.root
  have b : Bud a := X.bud ..
  obtain ⟨t,ht⟩ := Seam.exists_box b.2
  let T := max t 0
  obtain ⟨H,hH⟩ := (b.2.isCompact_range a.continuous).bddAbove
  let z := max ((2*T + 3 * (v.period+1)) / (1/2)^2 * H) (Real.exp (- -T) * u / (1-1/2)^2)
  have hi := l.1.1 Y.rooted
  have nq := smul_nonneg n k.nonneg
  refine ⟨z, (J.port M X).earn hi X.rooted
    (X.branch K (Finset.mem_erase.mpr ⟨ne,hi⟩)) nq ?_⟩
  have nz : 0 ≤ z := le_max_of_le_right (by positivity)
  refine (w M).sector_guard r ne b.1 (lo := -T) (L := 2*T)
    (mul_nonneg (by norm_num) (le_max_right ..))
    (fun y hy => by
      rw [show -T + 2*T = T by ring]
      exact abs_le.mp ((ht y hy.ne').trans (le_max_left ..)))
    (fun _ => hH (Set.mem_range_self _)) (η := 1/2) (by norm_num) (by norm_num)
    (smul_nonneg nz c.nonneg) nq ?_
  intro x nx y ny
  have m : x.rational = v ∧ x.pinPoint ∈ V := by
    by_contra neg
    simp [k _,neg] at nx
  have col : TimeGroup.gal K y ∈ X.tint Y.root := by
    by_contra neg
    simp [Test.edge, Seam.tint_apply,neg] at ny
  have d : (y • x).pinPoint ∈ U := by
    rw [PlacePt.pinPoint_smul]
    exact go _ col _ m.2 m.1
  simp only [Voice.smul_apply, k _, c _, d, PlacePt.pinPoint_rational, PlacePt.rational_smul,
    m, and_self, ite_true, mul_one]
  exact ⟨le_max_left ..,le_max_right ..⟩

lemma shade_ship (l : X ≤ Y) {y}
    (hy : J.Dusk M Y v (g Y.root • basePt v) y) :
    (J.thin M l).loc v y ∈ J.shade M X v g := by
  obtain ⟨U,⟨p,c⟩,m,d⟩ := hy
  by_cases e : Y.root = X.root
  · rw [e] at m
    exact J.shade_dark ⟨_,c⟩ m (J.dark_plain M l e.symm d)
  intro h
  have i : Y.root ∈ X.leaves := Finset.mem_erase.mpr ⟨e,l.1.1 Y.rooted⟩
  let s := X.hue Y.root g
  let V := {x | s • x ∈ U}
  have k : Checkers v V (s⁻¹ • p) := fun x => by simp [c _,V]
  obtain ⟨F,u⟩ := p.eventually_through.exists
  let C : Test.Sand := ⟨_, F.U.isClopen.preimage
    (continuous_id.mul (continuous_const (y:=s⁻¹)))⟩
  let Z := X.stripe Y.root C
  refine ⟨Z, X.stripe_patch _ _, (Test.stripe_mem i).mpr ⟨h, ?_⟩,
    V,⟨_,k⟩,by simpa [V,s,Test.hue,mul_smul],?_⟩
  · change s * s⁻¹ ∈ F.U
    simp
  rw [J.thinner]
  refine J.ship_color r w (show Z ≤ Y from (X.stripe_patch _ _).le.trans l) e c k ?_ d
  intro t a x hx hv
  simp only [Z,Test.stripe,Function.update_self] at a
  have eq : (t • x).place F = (s • x).place F := (place_eq_orbit ..).mpr
    ⟨_,a.2,by simp [mul_smul]⟩
  change _ ∈ U at hx
  simpa [c _, hv,hx] using u eq

theorem localizes : J.Localizes := by
  intro M X Y l v g y hy
  rw [Submodule.mem_comap]
  by_cases m : g ∈ X.labels
  · obtain ⟨T,p,n,d⟩ := hy (l.2 m)
    obtain ⟨_,q,a,b⟩ := Test.around l p m n
    apply J.shade_patch q a
    rw [J.thinner, ←J.thinner M b p.le]
    exact J.shade_ship r w b (by rwa [p.root])
  exact J.shade_off m _

end Spine
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
