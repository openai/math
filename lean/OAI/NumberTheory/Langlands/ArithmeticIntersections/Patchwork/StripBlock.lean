module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Route

/-!
# Connector block algebra and valuation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork

open Filter
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {I : Type} {S : Specs I}
variable [Rows C] {L : LabelCat C S.sensors} [L.Law] {A B : Row L.cat}
namespace Mat

variable {S T U V : Space C}

omit [Tensor C] [Rows C] in
lemma off_diag {a : Mat S V} {b : Mat T U} (h : b = 0 ∨ a = 0) :
    (Mat.fst ≫ₛ a ≫ₛ Mat.inr + Mat.snd ≫ₛ b ≫ₛ Mat.inl :
        Mat (S.pad T) (U.pad V)).OffDiag := by
  rcases h with rfl|rfl
  · left
    rw [zero_seq, seq_zero, add_zero]
    rintro (x|x) (y|y) h
    · rw [← seq_assoc, seq_inr_inl] at h; contradiction
    · exact ⟨rfl,rfl⟩
    all_goals rw [fst_seq_inr] at h; contradiction
  · right
    rw [zero_seq, seq_zero, zero_add]
    rintro (x|x) (y|y) h
    · rw [snd_seq_inl] at h; contradiction
    · rw [snd_seq_inl] at h; contradiction
    · exact ⟨rfl,rfl⟩
    · rw [← seq_assoc, seq_inl_inr] at h; contradiction

end Mat

namespace Film.Strip

variable {D A' B' : Row L.cat} {F : Film L}
variable {x : F.Strip A} {y : F.Strip B} {z : F.Strip D}
variable {x' : F.Strip A'} {y' : F.Strip B'}
variable {f : Mor A.obj B.obj} {g : Mor B.obj D.obj} {f' : Mor A'.obj B'.obj}
variable (hv : F.Lawful)
variable (x y z x' y') (h : A.Same A') (k : B.Same B')

lemma matrix_zero (i : I) : (x.block 0 y i).matrix = 0 := by
  change _ ≫ₛ _ ≫ₛ _ = _
  rw [map_zero, Mat.zero_seq, Mat.seq_zero]

lemma row (f : Mor h.sum.obj B.obj) :
    ∀ᶠ i in F.U.f,
    ((x.sum h x').block f y i).matrix =
      Mat.fst ≫ₛ (x.block (bip.inl ≫ₐ f) y i).matrix +
      Mat.snd ≫ₛ (x'.block (bip.inr ≫ₐ f) y i).matrix := by
  filter_upwards [Projection.map_seq A h.sum B bip.inl f,
    Projection.map_seq A' h.sum B bip.inr f] with i p q
  simp only [block, Patch.connect, sum, Patch.sum, p, q,
    Mat.add_seq, Mat.seq_assoc]

lemma col (f : Mor A.obj k.sum.obj) :
    ∀ᶠ i in F.U.f,
    (x.block f (y.sum k y') i).matrix =
      (x.block (f ≫ₐ bip.fst) y i).matrix ≫ₛ Mat.inl +
      (x.block (f ≫ₐ bip.snd) y' i).matrix ≫ₛ Mat.inr := by
  filter_upwards [Projection.map_seq A k.sum B f bip.fst,
    Projection.map_seq A k.sum B' f bip.snd] with i p q
  simp only [block, Patch.connect, sum, Patch.sum, p, q,
    Mat.seq_add, Mat.seq_assoc]

lemma square (f : Mor h.sum.obj k.sum.obj) :
    ∀ᶠ i in F.U.f,
    ((x.sum h x').block f (y.sum k y') i).matrix =
      (x.block (bip.inl ≫ₐ f ≫ₐ bip.fst) y i).matrix.pad
        (x'.block (bip.inr ≫ₐ f ≫ₐ bip.snd) y' i).matrix +
      (Mat.fst ≫ₛ (x.block (bip.inl ≫ₐ f ≫ₐ bip.snd) y' i).matrix ≫ₛ Mat.inr +
       Mat.snd ≫ₛ (x'.block (bip.inr ≫ₐ f ≫ₐ bip.fst) y i).matrix ≫ₛ Mat.inl) := by
  filter_upwards [col (x.sum h x') y y' k f,
    row x y x' h (f ≫ₐ bip.fst), row x y' x' h (f ≫ₐ bip.snd)] with i c p q
  rw [c, p, q, Mat.pad]
  simp only [Mat.add_seq, Mat.seq_assoc]
  have rearr {M : Type} [AddCommSemigroup M] (a b c d : M) :
      a+b+(c+d) = a+d+(c+b) := by ac_rfl
  exact rearr ..

lemma block_zero (i) : x.block 0 y i = ⟨(x.patch i).lower,(y.patch i).upper,0⟩ :=
  congrArg (Block.mk _ _) (matrix_zero x y i)

lemma block_sum (f : Mor A.obj B.obj) (f' : Mor A'.obj B'.obj) :
    ∀ᶠ i in F.U.f,
    (x.sum h x').block (bip.map f f') (y.sum k y') i = x.block f y i + x'.block f' y' i := by
  filter_upwards [square x y x' y' h k (bip.map f f')] with i sq
  refine congrArg (Block.mk _ _)
    (show ((x.sum h x').block (bip.map f f') (y.sum k y') i).matrix =
      (x.block f y i).matrix.pad (x'.block f' y' i).matrix from ?_)
  rw [sq, bip.map_fst, bip.map_snd]
  rw [bip.inl_fst_seq, bip.inl_snd_seq, bip.inr_fst_seq, bip.inr_snd_seq, matrix_zero, matrix_zero,
    Mat.zero_seq, Mat.zero_seq, Mat.seq_zero, Mat.seq_zero, add_zero, add_zero]

lemma block_face (u : Mor h.sum.obj k.sum.obj)
    (hu : bip.inr ≫ₐ u ≫ₐ bip.fst = 0 ∨ bip.inl ≫ₐ u ≫ₐ bip.snd = 0) :
    ∀ᶠ i in F.U.f,
    let c := x.block (bip.inl ≫ₐ u ≫ₐ bip.fst) y i
    let d := x'.block (bip.inr ≫ₐ u ≫ₐ bip.snd) y' i
    ∃ m, Mat.OffDiag m ∧
      (x.sum h x').block u (y.sum k y') i =
        { (c+d) with matrix := c.matrix.pad d.matrix + m } := by
  filter_upwards [square x y x' y' h k u] with i sq
  refine ⟨_, ?_, congrArg (Block.mk _ _) sq⟩
  apply Mat.off_diag
  rcases hu with hu | hu
  · left; rw [hu, matrix_zero]
  · right; rw [hu, matrix_zero]

lemma block_mul (f : Mor A.obj B.obj) (f' : Mor A'.obj B'.obj) :
    ∀ᶠ i in F.U.f,
    (x.mul x').block (f ⊗ₐ f') (y.mul y') i = x.block f y i * x'.block f' y' i := by
  filter_upwards [Projection.mul_nat A B A' B' f f'] with i nat
  refine congrArg (Block.mk _ _)
    (show ((x.mul x').block (f ⊗ₐ f') (y.mul y') i).matrix =
      (x.block f y i).matrix ⊗ₛ (x'.block f' y' i).matrix from ?_)
  simp only [mul, block, Patch.connect, Patch.act, Patch.tensor, Mat.seq_assoc]
  rw [← Mat.seq_assoc _ ((F.proj i).map _ _ _), ← nat,
    Mat.seq_assoc, Space.Iso.hom_inv_seq, Mat.tensor_seq, Mat.tensor_seq]

lemma block_sew (B : Row L.cat) (f : Mor A.obj B.obj) (g : Mor B.obj D.obj) :
    ∀ᶠ i in F.U.f,
    x.block (f ≫ₐ g) z i = ⟨(x.patch i).lower, (z.patch i).upper,
      (x.block f (F.origin B) i).matrix ≫ₛ ((F.origin B).block g z i).matrix⟩ := by
  filter_upwards [Projection.map_seq A B D f g] with i c
  simp only [block, Patch.connect, origin, Patch.origin, c]
  erw [Mat.id_seq, Mat.seq_id, Mat.seq_assoc, Mat.seq_assoc]

lemma block_pre {i m}
    (c : (F.proj i).map A D (f ≫ₐ g) =
      (F.proj i).map A B f ≫ₛ (F.proj i).map B D g)
    (h : (x.patch i).fan ≫ₛ (F.proj i).map A B f =
      m ≫ₛ (y.patch i).fan) :
    x.block (f ≫ₐ g) z i = ⟨(x.patch i).lower, (z.patch i).upper,
      m ≫ₛ (y.block g z i).matrix⟩ := by
  simp only [block, Patch.connect, c, ← Mat.seq_assoc]
  rw [h]

lemma block_post {i m}
    (c : (F.proj i).map A D (f ≫ₐ g) =
      (F.proj i).map A B f ≫ₛ (F.proj i).map B D g)
    (h : (F.proj i).map B D g ≫ₛ (z.patch i).collect =
      (y.patch i).collect ≫ₛ m) :
    x.block (f ≫ₐ g) z i = ⟨(x.patch i).lower, (z.patch i).upper,
      (x.block f y i).matrix ≫ₛ m⟩ := by
  simp only [block, Patch.connect, c, Mat.seq_assoc, h]

variable {x y}

lemma Good.block (hx : x.Good) (hy : y.Good) (f) :
    ∀ᶠ i in F.U.f, (x.block f y i).Good := by
  filter_upwards [hx, hy] with i hx hy using hx.connect hy _

end Film.Strip

namespace Film

open scoped Topology

variable {D A' B' : Row L.cat} {F : Film L}
variable {x : F.Strip A} {y : F.Strip B} {z : F.Strip D}
variable {x' : F.Strip A'} {y' : F.Strip B'}
variable {f : Mor A.obj B.obj} {g : Mor B.obj D.obj} {f' : Mor A'.obj B'.obj}
variable (hv : F.Lawful)
variable {J K : ℝ}

lemma charge_mul (A B : Row L.cat) (J) (i) :
    charge (A*B) J i = charge A J i + charge B J i := by
  unfold charge
  rw [Row.lLab_mul]
  change J * Real.log (Nat.card ((A.lLab.flat i) × (B.lLab.flat i))) = _
  rw [Nat.card_prod, Nat.cast_mul, Real.log_mul, mul_add]
  all_goals exact_mod_cast Nat.card_pos.ne'

lemma charge_eq (h : A.Same B) (J) : charge A J =ᶠ[S.fog.f] charge B J := by
  obtain ⟨g⟩ := SG.cl_eq.mp h.lLab
  filter_upwards [g.allows] with i ⟨e,_⟩
  unfold charge
  rw [Nat.card_congr e]

namespace Strip

include hv

theorem Route.pre (h : A.Same B) (hf : x.Route f y) (hz : z.Good) (hJ : 0 < J) (g) :
    x.val (f ≫ₐ g) z J ≤ y.val g z J := by
  obtain ⟨hx, hy, n, hn⟩ := hf
  unfold val
  apply nlim.mono_of_error hv.scale (hv.toll n) (charge_eq h J)
  filter_upwards [hv.tariff,hx,hy,hz,hn, Projection.map_seq A B D f g] with i hi hx hy hz hm c
  obtain ⟨m, wm, eq⟩ := hm.lower
  rw [raw, block_pre x y z (c _) eq]
  exact hi.pre hx.1 hy.1 hz.2 wm _ (mul_pos (hv.scale _) hJ)

theorem Route.post (hg : y.Route g z) (hx : x.Good) (hJ : 0 < J) (f) :
    x.val (f ≫ₐ g) z J ≤ x.val f y J := by
  obtain ⟨hy, hz, n, hn⟩ := hg
  apply nlim.mono_of_error hv.scale (hv.toll n) (Eventually.of_forall fun _ => rfl)
  filter_upwards [hv.tariff,hx,hy,hz,hn, Projection.map_seq A B D f g] with i hi hx hy hz hm c
  obtain ⟨m, wm, eq⟩ := hm.upper
  rw [raw, block_post x y z (c _) eq]
  exact hi.post hx.1 hy.2 hz.2 wm _ (mul_pos (hv.scale _) hJ)

theorem val_zero (hx : x.Good) (hy : y.Good) (hJ : 0 < J) : x.val 0 y J = ⊥ := by
  apply nlim.bot hv.scale
  filter_upwards [hv.tariff,hx,hy] with i hi hx hy
  rw [raw, block_zero]
  exact hi.zero hx.1 hy.2 (mul_pos (hv.scale _) hJ)

lemma tendsto_shift (t : ℝ) : Tendsto (fun i => F.s i * t / F.s i) F.U.f (𝓝 t) := by
  simpa only [mul_div_cancel_left₀ _ (hv.scale _).ne'] using tendsto_const_nhds (x := t)

theorem val_shift_left (hx : x.Good) (hy : y.Good) (f) (hJ : 0 < J) (t : ℝ) :
    (x.shift t).val f y J = x.val f y J + ↑t := by
  unfold val
  rw [← nlim.shift hv.scale (tendsto_shift hv t)]
  apply nlim.congr (Eventually.of_forall fun _ => rfl)
  filter_upwards [hv.tariff,hx,hy] with i hi hx hy
  exact hi.shift_lower hx.1 hy.2 _ _ (mul_pos (hv.scale _) hJ)

theorem val_shift_right (hx : x.Good) (hy : y.Good) (f) (hJ : 0 < J) (t : ℝ) :
    x.val f (y.shift t) J = x.val f y J + ↑(-t) := by
  unfold val
  rw [← nlim.shift hv.scale (tendsto_shift hv (-t))]
  apply nlim.congr (Eventually.of_forall fun _ => rfl)
  filter_upwards [hv.tariff,hx,hy] with i hi hx hy
  rw [mul_neg]
  exact hi.shift_upper hx.1 hy.2 _ _ (mul_pos (hv.scale _) hJ)

theorem val_sum (h : A.Same A') (k : B.Same B')
    (hx : x.Good) (hy : y.Good) (hx' : x'.Good) (hy' : y'.Good)
    (f : Mor A.obj B.obj) (f' : Mor A'.obj B'.obj) (hJ : 0 < J) :
    expAt J ((x.sum h x').val (bip.map f f') (y.sum k y') J) =
      expAt J (x.val f y J) + expAt J (x'.val f' y' J) := by
  have eq : charge h.sum J = charge A J := by
    unfold charge
    rw [Row.lLab_sum]
  unfold val
  rw [eq, nlim.congr (charge_eq h.symm J) (Eventually.of_forall fun _ => rfl)]
  apply nlim.exp_sum hv.scale hJ (hv.width hJ)
  filter_upwards [hv.tariff,hx.block hy f,hx'.block hy' f', block_sum x y x' y' h k f f'] with
    i hi a b sq
  rw [raw, sq]
  exact hi.sum a b (mul_pos (hv.scale _) hJ)

theorem val_face (h : A.Same A') (k : B.Same B')
    (hx : x.Good) (hy : y.Good) (hx' : x'.Good) (hy' : y'.Good)
    (u : Mor h.sum.obj k.sum.obj)
    (hu : bip.inr ≫ₐ u ≫ₐ bip.fst = 0 ∨ bip.inl ≫ₐ u ≫ₐ bip.snd = 0)
    (hJ : 0 < J) :
    expAt J (x.val (bip.inl ≫ₐ u ≫ₐ bip.fst) y J) +
      expAt J (x'.val (bip.inr ≫ₐ u ≫ₐ bip.snd) y' J) ≤
        expAt J ((x.sum h x').val u (y.sum k y') J) := by
  rw [← val_sum hv h k hx hy hx' hy' _ _ hJ]
  apply expAt.mono hJ
  apply nlim.mono hv.scale (Eventually.of_forall fun _ => rfl)
  filter_upwards [hv.tariff,hx,hy,hx',hy',
    block_sum x y x' y' h k (bip.inl ≫ₐ u ≫ₐ bip.fst) (bip.inr ≫ₐ u ≫ₐ bip.snd),
    block_face x y x' y' h k u hu] with
    i hi hx hy hx' hy' sq face
  obtain ⟨m, hm, eq⟩ := face
  rw [raw, raw, sq, eq]
  exact hi.face (hx.connect hy _) (hx'.connect hy' _) hm (mul_pos (hv.scale _) hJ)

theorem val_mul (hx : x.Good) (hy : y.Good) (hx' : x'.Good) (hy' : y'.Good)
    (hf : x.val f y J < ⊤) (hf' : x'.val f' y' J < ⊤) (hJ : 0 < J) :
    (x.mul x').val (f ⊗ₐ f') (y.mul y') J = x.val f y J + x'.val f' y' J := by
  unfold val at *
  rw [← nlim.add hv.scale hf hf']
  apply nlim.congr (Eventually.of_forall fun i => charge_mul ..)
  filter_upwards [hv.tariff,hx.block hy f,hx'.block hy' f', block_mul x y x' y' f f'] with
    i hi a b sq
  rw [raw, sq]
  exact hi.mul a b (mul_pos (hv.scale _) hJ)

theorem val_sew (h : A.Same B) (hx : x.Good) (hz : z.Good)
    (hf : x.val f (F.origin B) J < ⊤) (hg : (F.origin B).val g z K < ⊤)
    (hJ : 0 < J) (hK : 0 < K) :
    x.val (f ≫ₐ g) z (J+K) ≤ x.val f (F.origin B) J + (F.origin B).val g z K := by
  unfold val at *
  rw [← nlim.add hv.scale hf hg]
  apply nlim.mono hv.scale
  · filter_upwards [charge_eq h K] with i c
    rw [← c]
    exact add_mul ..
  filter_upwards [hv.tariff,hv.fits,hx,hz, block_sew x z B f g] with i hi fit hx hz sq
  rw [raw, sq, mul_add]
  exact hi.sew hx.1 hz.2 (S := (F.proj i).space B) (fit.ok B.lBase)
    _ _ (mul_pos (hv.scale _) hJ) (mul_pos (hv.scale _) hK)

omit hv in
lemma mul_small {a : ℝ} (ha : 0 < a) {z : EReal} (hz : z < ⊤) : ↑a * z < ⊤ := by
  induction z with
  | top => exact (lt_irrefl _ hz).elim
  | bot => rw [EReal.coe_mul_bot_of_pos ha]; exact bot_lt_top
  | coe => rw [← EReal.coe_mul]; exact EReal.coe_lt_top _

theorem val_convex (hx : x.Good) (hy : y.Good) (hJ : 0 < J) (hK : 0 < K)
    (hf : x.val f y J < ⊤) (hg : x.val f y K < ⊤)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    x.val f y (a*J + b*K) ≤ ↑a * x.val f y J + ↑b * x.val f y K := by
  have h₁ := mul_small ha hf
  have h₂ := mul_small hb hg
  unfold val at *
  rw [← nlim.mul ha] at h₁ ⊢
  rw [← nlim.mul hb] at h₂ ⊢
  rw [← nlim.add hv.scale h₁ h₂]
  apply nlim.mono hv.scale
  · refine Eventually.of_forall fun i => ?_
    unfold charge
    rw [add_mul, mul_assoc a, mul_assoc b]
  filter_upwards [hv.tariff,hx.block hy f] with i hi h
  rw [raw, mul_add, mul_left_comm _ a, mul_left_comm _ b]
  exact hi.convex h ha hb hab (mul_pos (hv.scale _) hJ) (mul_pos (hv.scale _) hK)

end Strip
end Film
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork
