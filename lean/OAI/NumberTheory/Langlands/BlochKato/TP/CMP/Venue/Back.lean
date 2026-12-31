module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Shutter
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Album.Recovery
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Edge

/-!
# Arc recovery

The recovery input is stated in wire coordinates. Here we pass to
the formal geometric cochains via vertex and edge readings.
For a system of quiet crossed homomorphisms `b v`, if `dx` is minus
the local shot then there is a crossed homomorphism `r` at level N,
restricting on decomposition groups to `b v` up to coboundaries.
If `x` has degree 1, recovery also represents it by a shot.

In particular this works with zero local input, for any H¹ class.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

noncomputable section
open DC Function Finset

open Album Album.Library
open scoped ENNReal Classical

namespace Venue

open GroupTheory.Langlands

open GC (Row)

variable {E : Point} {W : Nominal E.R} {B : Album W}
variable {S : Finset VPlace} {h : ℝ}
variable (V : Venue B) (c : Scene S h)
variable (A : Coat S)

abbrev Echo (W : Nominal E.R) (A : Coat S) := AbsGal ℚ → W.val A.M

section

variable {A} {r : Echo W A} (hr : Crossed A.dye r)

include hr in
lemma equiv_diff (σ g k : AbsGal ℚ) :
    r (σ*k) - r (σ*g) = W.map (A.dye σ) (r k - r g) := by
  rw [hr.mul, hr.mul, add_sub_add_right_eq_sub, map_sub]

def diff (v : VPlace) : packet W A.dye v 1 :=
  ⟨fun x => r x.2.1 - r x.1,
    (hr.lc.comp_continuous (continuous_fst.comp continuous_snd)).sub
      (hr.lc.comp_continuous continuous_fst),
    fun _ x => equiv_diff hr _ x.1 x.2.1⟩

lemma d_diff (v : VPlace) : packet.d (diff hr v) = 0 := by
  apply Subtype.ext
  funext ⟨g,k,l,_⟩
  change (r l - r k) - ((r l - r g) - (r k - r g)) = 0
  abel

include hr V in
lemma echo_one : r 1 = 0 := by
  have e := hr.mul 1 1
  rw [one_mul, V.act_one] at e
  exact (add_eq_right.mp e.symm)

include hr V in
lemma scan (u w) :
    W.map (A.dye u) (r w⁻¹ - r u⁻¹) = r (u*w⁻¹) := by
  rw [← equiv_diff hr, mul_inv_cancel, V.echo_one hr, sub_zero]

end

section

variable {A} {b : ↥S → Echo W A} (hb : ∀ v, Crossed A.dye (b v))

abbrev track : Packets W A 1 := fun v => diff (hb v) v

private abbrev pix (x : V.geo c A) (i : ℕ) := (V.core c A).atVertex Set.univ i x

private lemma read_photo (D : ShortFan h) (i j : ℕ) (lt : i < j)
    (sub : {i,j} ⊆ D.val.face) (f : Packets W A 1)
    (z : ↥S → Labels → W.val A.M)
    (e : ∀ (v : ↥S) (g : Labels),
      W.map (A.dye (g D.val.root)) ((f v).val ((g i)⁻¹,(g j)⁻¹,())) = z v g) :
    (V.core c A).read Set.univ D {i,j} (V.shoot c A 1 f) =
      (B.curve A.M D.val.test).mkP S ((B.fil _ _).mer S)
        (fun v => B.showAt D.val.test v (z v)) := by
  rw [V.read_shoot c A f sub (by simp [lt.ne])]
  congr 1
  funext v
  rw [rawValue]
  congr 1
  funext g
  rw [wireValue, faceRow_pair lt]
  exact e _ _

private lemma read_dpix (D : ShortFan h) (i j : ℕ) (lt : i < j)
    (hi : D.val ≤ Fan.vertex i) (hj : D.val ≤ Fan.vertex j) (x : V.geo c A) :
    (V.core c A).read Set.univ D {i,j} ((V.geo c A).d x) =
      B.send S A.dye hj (V.pix c x j) - B.send S A.dye hi (V.pix c x i) :=
  (V.core c A).read_d_pair (Set.mem_univ _) (Set.mem_univ _) lt D hi hj x

private lemma links {H : ℝ} (le : H ≤ h) (x : V.geo c A)
    (dx : (V.geo c A).d x = - V.shoot c A 1 (track hb)) :
    B.Links A.dye H b (V.pix c x) := by
  intro i j ne F short eq root hi hj
  let D : ShortFan h := ⟨F,short.mono le⟩
  rw [add_sub_assoc]
  change D.val.root = i at root
  rcases lt_or_gt_of_ne ne with lt|lt
  · erw [← V.read_dpix c D i j lt hi hj x, dx, map_neg,
      ← V.read_photo c D i j lt eq.ge (track hb), add_neg_cancel]
    intro v g
    rw [root]
    exact V.scan (hb v) _ _
  · have sub : {j,i} ⊆ D.val.face := ((pair_comm i j).symm.trans eq.symm).le
    rw [← neg_sub]
    erw [← V.read_dpix c D j i lt hj hi x, dx, ← map_neg (V.shoot _ _ _),
      ← V.read_photo c D j i lt sub (-track hb), add_neg_cancel]
    intro v g
    change W.map _ (- (b v (g i)⁻¹ - b v (g j)⁻¹)) = _
    rw [root, neg_sub]
    exact V.scan (hb v) _ _

private def home {v : VPlace} (y : Echo W A) (lc : IsLocallyConstant y)
    (loc : ∀ g σ, y (g * v.loc.galMap σ) = y g) : packet W A.dye v 0 :=
  ⟨fun x => W.map (A.dye x.1) (y x.1⁻¹), by
    have h := A.good.locallyConstant.prodMk (lc.comp_continuous continuous_inv)
    exact (h.comp (fun p => W.map p.1 p.2)).comp_continuous continuous_fst,
   fun σ x => by
    change W.map (A.dye (_ * x.1)) (y (_ * x.1)⁻¹) = _
    rw [mul_inv_rev, ← map_inv, loc, V.act_mul]⟩

private lemma rep (x : V.geo c A) (px : (V.geo c A).p 1 x = x)
    (y : ↥S → Echo W A) (ey : V.pix c x = B.vertices y)
    (lc : ∀ v, IsLocallyConstant (y v))
    (loc : ∀ (v : ↥S) g σ, y v (g * v.val.loc.galMap σ) = y v g) :
    V.shoot c A 0 (fun v => V.home (y v) (lc v) (loc v)) = x := by
  apply (V.core c A).vertices_ext (V.shoot_p c A _) px
  intro i _
  change _ = V.pix c x i
  rw [ey, vertices, Sys.atVertex, V.read_shoot c A _ (show {i} ⊆ (point h i).val.face from le_rfl)
    (by simp)]
  congr 1
  funext v
  rw [rawValue]
  congr 1
  funext g
  rw [wireValue, faceRow_singleton]
  change W.map (A.dye (g i)) (W.map (A.dye (g i)⁻¹) (y v (g i)⁻¹⁻¹)) = _
  rw [← V.act_mul, mul_inv_cancel, V.act_one, inv_inv]

lemma back {H : ℝ} (pos : 0 < H) (le : H ≤ h) {N} (recov : B.Recovers N H)
    (triv : A.TrivialOn N)
    (quiet : ∀ v : ↥S, Quiet A.dye N H v (b v))
    (x : V.geo c A) (dx : (V.geo c A).d x = - V.shoot c A 1 (track hb)) :
    ∃ (r : Echo W A) (z : ↥S → W.val A.M) (f : Packets W A 0),
      Crossed A.dye r ∧ (∀ g ∈ N, r g = 0) ∧
      (∀ (v : ↥S) σ, let g := v.val.loc.galMap σ
                     r g = b v g + W.map (A.dye g) (z v) - z v) ∧
      (∀ v g, (f v).val (g,()) = r g - b v g + z v) ∧
      ((V.geo c A).p 1 x = x → V.shoot c A 0 f = x) := by
  have scene : Scene S H := ⟨pos,c.arch,fun q e => le.trans (c.avoids q e)⟩
  obtain ⟨r,y,hr,kill,lc,loc,e,ey⟩ := recov scene A.M A.dye A.good triv b hb quiet _
    (V.links c hb le x dx)
  refine ⟨r,fun v => y v 1,_,hr,kill,?_,?_,fun px => V.rep c x px y ey lc loc⟩
  · intro v σ
    dsimp only
    rw [e v _ 1, mul_one]
    rw [show y v _ = y v 1 from (by simpa using loc v 1 σ :
      y v (v.val.loc.galMap σ) = y v 1)]
  · intro v g
    change W.map _ (y v g⁻¹) = _
    rw [e v g g⁻¹, mul_inv_cancel]
    abel

end

variable {H : ℝ} (pos : 0 < H) (le : H ≤ h) {N} (recov : B.Recovers N H)
variable (triv : A.TrivialOn N)
include pos le recov triv

lemma back_one (x : (V.geo c A).H 1) :
    ∃ (r : Echo W A) (z : ↥S → W.val A.M) (f : Packets W A 0),
      Crossed A.dye r ∧ (∀ g ∈ N, r g = 0) ∧
      (∀ (v : ↥S) σ, let g := v.val.loc.galMap σ
                     r g = W.map (A.dye g) (z v) - z v) ∧
      (∀ v g, (f v).val (g,()) = r g + z v) ∧
      (V.geo c A).cls 1 (V.shoot c A 0 f) = x := by
  obtain ⟨x,px,dx,rfl⟩ := (V.geo c A).exists_cls x
  let b (_ : ↥S) : Echo W A := fun _ => 0
  have hb : ∀ v, Crossed A.dye (b v) :=
    fun _ => ⟨IsLocallyConstant.const _, fun _ _ => by simp [b]⟩
  have z : track hb = 0 :=
    funext fun _ => Subtype.ext (funext fun _ => sub_self _)
  obtain ⟨r,y,f,hr,k,loc,e,shot⟩ := V.back c hb pos le recov triv
    (fun _ => .inl (fun _ _ => rfl)) x (by rw [dx,z,map_zero,neg_zero])
  simp only [b, zero_add, sub_zero] at e loc
  exact ⟨r,y,f,hr,k,loc,e,by rw [shot px]⟩

lemma recover (large : ∀ g, GS.pi S g = 1 → g ∈ N) (x : (V.geo c A).H 1) :
    ∃ f : Packets W A 0, (Packets.d f).Global ∧
      (V.geo c A).cls 1 (V.shoot c A 0 f) = x := by
  obtain ⟨r,z,f,hr,k,-,e,hx⟩ := V.back_one c A pos le recov triv x
  have fac {g l} (eq : GS.pi S g = GS.pi S l) : r g = r l := by
    have m := large (g⁻¹*l) (by rw [map_mul,map_inv,eq,inv_mul_cancel])
    have h := hr.mul g (g⁻¹*l)
    rw [mul_inv_cancel_left, k _ m, map_zero, zero_add] at h
    exact h.symm
  refine ⟨f, ⟨fun p => r p.2.1 - r p.1,
    (hr.lc.comp_continuous (continuous_fst.comp continuous_snd)).sub
      (hr.lc.comp_continuous continuous_fst),
    fun σ y => equiv_diff hr σ y.1 y.2.1, ?_, ?_⟩, hx⟩
  · intro y w eq
    exact congrArg₂ (· - ·) (fac (congrArg (fun p => p.2.1) eq)) (fac (congrArg Prod.fst eq))
  · intro v
    funext ⟨g,l,_⟩
    change (f v).val _ - (f v).val _ = _
    rw [e,e,add_sub_add_right_eq_sub]

end Venue

end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
