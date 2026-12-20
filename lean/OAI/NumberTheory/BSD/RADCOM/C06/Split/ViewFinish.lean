module
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.View
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Game
import OAI.NumberTheory.BSD.RADCOM.C06.Split.CellGame
import OAI.NumberTheory.BSD.RADCOM.C06.Split.Cylinder

/-!
# Coupled views

The two views on an anchored pair are cylinder extensions followed by restriction to edge
events; on invariant cuts this respects all required operations. Their mixed rectangular
cell law follows from conditioning on a padded pair.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet Ob Cut Arr Coh Label Filter TopologicalSpace
open scoped Topology

variable {W : Coh} [W.Strict]

private lemma GM (P Q : W.C.Ob) : gen (P*Q) = gen P * gen Q := by wt

variable {G : Type} [MeasurableSpace G] [Group G] {o : Root W G}
  {d : Duel o} {s : Shore o} {P Q : W.C.Ob} {x y : W.G.Cut}

lemma Shore.sees_le (h : s.domain.Sees P x) : x ≤ (gen P * gen s.B).full := by
  rw [← GM]
  exact h.2.reg.le

lemma Shore.Valid.sound [MeasurableMul₂ G] [W.Metric] [W.TensorCompat]
    (v : s.Valid) : s.domain.Sound where
  anchor := v.bundle
  bundle h := h.1
  reg h := h.2.reg
  old h := ⟨h.bundle, v.inv_full.pad h⟩
  inf h k := ⟨h.1, h.2.inf k.2⟩
  sup h k := ⟨h.1, h.2.sup k.2⟩
  left a h := ⟨a.mul h.1, by rw [← pad_pad]; exact h.2.pad a.reg_full⟩
  map i h := ⟨i.right, v.inv_map i h.2⟩
  opt h k l t := ⟨h.1, (v.pad h.1).inv_peak ⟨h.2, k.2, l⟩ t⟩
  closed {P} a := by
    apply IsSeqClosed.isClosed
    intro f z h t
    obtain ⟨m, e⟩ := (Metric.closed (a.mul v.bundle)).mem_of_tendsto t
      (.of_forall fun n => ⟨(h n).1.2.reg, (h n).2⟩)
    have u : Tendsto (fun n => (gen o.A).full * (f n).1) atTop (𝓝 ((gen o.A).full * z.1)) := by
      have l := (tendsto_iff_dist_tendsto_zero.mp t.fst_nhds).const_mul (OAI.NumberTheory.HeckeWeil.AR.len (gen o.A).full)
      rw [mul_zero] at l
      exact tendsto_iff_dist_tendsto_zero.mpr (l.congr fun n =>
        (dist_mul_left le_rfl (h n).1.2.reg.le m.le).symm)
    exact ⟨⟨a, m, (s.pad P).U.isClosed_stable.mem_of_tendsto u
      (.of_forall fun n => (h n).1.2.stable)⟩, e⟩

namespace Duel

variable {F : ℕ → Set G}

section

local notation "D" => d.l.B * d.r.B

lemma good (v : d.Valid) {B} {S : Sight B} (sound : S.toDomain.Sound)
    (slope : W.slope B = 1)
    (lift : W.C.Ob → W.G.Cut → W.G.Cut)
    (view : ∀ P x n, S.view P x n = lift P x ⊓ (gen P).full * d.cap F n)
    (reg : ∀ {P x}, S.Sees P x → W.Reg (P*(D)) (lift P x))
    (stable : ∀ {P x}, S.Sees P x → (d.V.tensorLeft (gen P)).Stable (lift P x))
    (old : ∀ {P x}, W.Reg P x → lift P (x * (gen B).full) = x * (gen (D)).full)
    (meet : ∀ {P x y}, S.Sees P x → S.Sees P y → lift P (x ⊓ y) = lift P x ⊓ lift P y)
    (join : ∀ P x y, lift P (x ⊔ y) = lift P x ⊔ lift P y)
    (left : ∀ {P Q x}, S.Sees Q x → lift (P*Q) ((gen P).full*x) = (gen P).full*lift Q x)
    (map : ∀ {P Q g x}, W.Integral P Q g → S.Sees P x →
      lift Q ((g * (gen B).id).map x) = (g * (gen (D)).id).map (lift P x)) :
    S.Good (D) (d.cap F) where
  toSound := sound
  slope := slope
  reg_view h n := by
    rw [view]
    exact (reg h).inf ((sound.bundle h).reg_full.mul (v.integral.reg _))
  old_view h n := by
    have k : d.cap F n ≤ (gen (D)).full := (v.integral.reg _).le
    rw [view, old h, mul_inf_mul_cut h.le le_rfl le_rfl k,
      inf_eq_left.mpr h.le, inf_eq_right.mpr k]
  view_inf h k := by
    funext n
    rw [Pi.inf_apply, view, view, view, meet h k, inf_inf_inf_comm _ ((gen _).full * _), inf_idem]
  view_sup h k := by
    funext n
    rw [Pi.sup_apply, view, view, view, join]
    simpa only [cut_tensorLeft, cap] using sup_inf_cut (stable h) (stable k) (F n)
  view_left _ h n := by
    rw [view, view, left h, GM, full_mul, mul_assoc]
    exact (mul_inf_cut le_rfl (reg h).le
      (((sound.bundle h).reg_full.mul (v.integral.reg _)).le)).symm
  view_map i h n := by
    rw [view, view, map i h, GM]
    simpa only [cut_tensorLeft, cap] using
      ((d.V.intertwines_id.tensorLeft i.on).map_inf_cut (stable h) (F n)).symm

end

section
variable [MeasurableMul₂ G] [MeasurableInv G] [W.Metric] [W.TensorCompat]

lemma left_good (v : d.Valid) (s : W.slope d.l.B = 1) :
    (d.leftSight F).Good (d.l.B * d.r.B) (d.cap F) := by
  refine good v v.left.sound s (fun _ x => x * (gen d.r.B).full)
    (fun _ _ _ => rfl) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro P x h
    rw [← mul_assoc]
    exact h.2.reg.mul v.right.bundle.reg_full
  · intro P x h
    exact ((v.padLeft h.1).stable h.2 v.right.inv_full).of_same (d.padLeft_V P).symm
  · intro P x h
    rw [GM, full_mul, mul_assoc]
  · intro P x y h k
    exact inf_mul_cut h.2.reg.le k.2.reg.le le_rfl
  · intros; rw [sup_mul_cut]
  · intros; rw [mul_assoc]
  · intro P Q g x i h
    have k := d.l.sees_le h
    rwₒ [GM, id_mul, ← mul_assoc, map_mul_id]

omit [MeasurableMul₂ G] [MeasurableInv G] [W.Metric] [W.TensorCompat] in
lemma right_cross (d : Duel o) (P) :
    (d.padRight P).V.Intertwines (d.V.tensorLeft (gen P))
      ((gen d.l.B).swap (gen P) * (gen d.r.B).id) := by
  have a := (d.V.into_insert_left (gen P)).inv (by wt)
  have i : (gen d.r.B).id.inv = (gen d.r.B).id :=
    (iso_id _).inv_eq_of_right rfl (by simp)
  rwₒ [Iso.inv_mul, inv_swap, i] at a
  exact a.of_same (d.padRight_V P) (.refl _)

lemma right_good (v : d.Valid) (s : W.slope d.r.B = 1) :
    (d.rightSight F).Good (d.l.B * d.r.B) (d.cap F) := by
  refine good v v.right.sound s (fun P => gcyl d.r.B P d.l.B)
    (fun _ _ _ => rfl) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro P x h
    have i := (W.isom_swap v.left.bundle h.1).mul (W.isom_id v.right.bundle)
    rw [mul_assoc, mul_assoc] at i
    exact i.reg_map (v.left.bundle.reg_full.mul h.2.reg)
  · intro P x h
    exact (d.right_cross P).map_stable ((v.padRight h.1).stable v.left.inv_full h.2)
  · intro P x h
    rw [gcyl, cyl_prod h.le le_rfl, GM, full_mul, mul_assoc]
  · intro P x y h k
    exact cyl_inf (d.r.sees_le h) (d.r.sees_le k) _
  · intros; exact cyl_sup ..
  · intro P Q x h
    rw [gcyl, GM, cyl_mul_left le_rfl (d.r.sees_le h)]
  · intro P Q g x i h
    rw [GM, id_mul, ← mul_assoc]
    exact (map_cyl i.on (by wt) (d.r.sees_le h) _).symm
end

local notation "M(" d "; " P "," Q ")" =>
  (Ob.id (gen P) * (Ob.swap (gen (Shore.B (Duel.l d))) (gen Q) *
    Ob.id (gen (Shore.B (Duel.r d)))))

lemma cross_isom (v : d.Valid) (p : W.Bundle P) (q : W.Bundle Q) :
    W.Isom ((P*d.l.B)*(Q*d.r.B)) (P*Q*(d.l.B*d.r.B)) M(d; P,Q) := by
  have i := (W.isom_id p).mul ((W.isom_swap v.left.bundle q).mul (W.isom_id v.right.bundle))
  simpa only [mul_assoc] using i

lemma cross_cut (d : Duel o) (P Q E) :
    M(d; P,Q).map ((d.pad P Q).V.cut E) = (gen (P*Q)).full * d.V.cut E := by
  rwₒ [pad, ((d.padRight Q).padLeft_V P).cut_eq, cut_tensorLeft, map_id_mul le_rfl,
    (d.right_cross Q).map_cut, Epi.im, inf_of_le_right, cut_tensorLeft, GM, full_mul, mul_assoc]

lemma cross_left (h : d.l.domain.Sees P x) (Q) :
    M(d; P,Q).map (x * (gen Q * gen d.r.B).full) =
      gcyl d.l.B P Q x * (gen d.r.B).full := by
  have k := d.l.sees_le h
  rwₒ [← mul_assoc, full_mul, ← mul_assoc, map_mul_id, gcyl, cyl_eq k]

lemma cross_right (h : d.r.domain.Sees Q y) (P) :
    M(d; P,Q).map ((gen P * gen d.l.B).full * y) =
      gcyl d.r.B (P*Q) d.l.B ((gen P).full * y) := by
  have k := d.r.sees_le h
  rwₒ [full_mul, mul_assoc, map_id_mul, gcyl, GM, cyl_mul_left le_rfl k]
  rfl

lemma cross_mixed (h : d.l.domain.Sees P x) (k : d.r.domain.Sees Q y) (n) :
    M(d; P,Q).map (x * y ⊓ (d.pad P Q).V.cut (F n)) =
      (d.leftSight F).mixed (d.rightSight F) P Q x y n := by
  have a := d.l.sees_le h
  have b := d.r.sees_le k
  have e := mul_inf_mul_cut a le_rfl le_rfl b
  rw [inf_eq_left.mpr a, inf_eq_right.mpr b] at e
  rwₒ [Mono.map_inf, cross_cut, ← e, Mono.map_inf, cross_left h, cross_right k]
  change _ = (_ ⊓ _) ⊓ (_ ⊓ _)
  conv_rhs => rw [inf_inf_inf_comm, inf_idem]
  rfl

variable [W.Metric] [W.TensorCompat]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MetrizableSpace G] [BorelSpace G]

lemma coupled (play : o.Play) (v : d.Base) (hF : ∀ n, MeasurableSet (F n))
    {p : Scale} (hp : ∀ n, p.mass n = o.game.prob d (F n)) :
    (d.leftSight F).Coupled (d.rightSight F) (d.l.B * d.r.B) (d.cap F) p where
  cap n := v.integral.reg _
  left := left_good v.toValid v.slopeL
  right := right_good v.toValid v.slopeR
  law {P Q x x' y y'} h h' hx k k' hy n := by
    obtain ⟨valid, scale⟩ := play.pad v.toValid h.1 k.1
    have m := (o.game.matches_prob d).smul _ scale
    rw [hp]
    have target := play.region v.max valid m h.2 h'.2 hx k.2 k'.2 hy (hF n)
    simp only [pad_l, pad_r, Shore.pad_B] at target
    refine Eq.trans ?_ target
    have b : Box ((d.pad P Q).l.B * (d.pad P Q).r.B) (x*y' ⊔ x'*y) (x'*y') :=
      ⟨(h.2.reg.mul k'.2.reg).sup (h'.2.reg.mul k.2.reg), h'.2.reg.mul k'.2.reg,
        sup_le (mul_le_mul' hx le_rfl) (mul_le_mul' le_rfl hy)⟩
    rw [region, ← (b.inf (valid.integral.reg (F n))).law_isom
      (cross_isom v.toValid h.1 k.1), sup_inf_cut (valid.stable h.2 k'.2) (valid.stable h'.2 k.2),
      Arr.map_sup, cross_mixed h k' n, cross_mixed h' k n, cross_mixed h' k' n]

end Duel

public theorem viewTheory [GameTheory] : ViewTheory where
  coupled v _ hF _ hp := Duel.coupled (GameTheory.play v.toValid.root) v hF hp

end OAI.NumberTheory.BSD.RADCOM.Split
