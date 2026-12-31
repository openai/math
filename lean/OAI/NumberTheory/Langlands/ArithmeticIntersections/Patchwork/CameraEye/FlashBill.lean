module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.CameraEye.FlashOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Strand

/-! # Interpolation for kit envelopes

Identifies the upper block price from a kit with a template bill,
after reversible cost-free port compression. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.CameraEye

open scoped Ac
open Measurements Template Reel BLine Set

variable {p : ℕ} [Fact p.Prime] {D : Ac.{0}} [Tensor D]
variable {E : CameraEye p D} {T : StudyOf p} {U : Region p}
variable {g g' : E.Flash} {A B C : Space D}

@[instance_reducible] def tariff (E : CameraEye p D) := E.q.tariff E.w

variable {H : ℝ}
section
variable (X Y : Panel E.canvas) {W : D}

@[reducible] private def replacePort (W : D) : Panel E.canvas :=
  ⟨⟨X.space.abc, W⟩, X.score, X.encoded⟩

variable {X Y}

private lemma pre_le (e : E.Good) (hH : 0 < H)
    (hx : X.Good) (hy : Y.Good) (hw : E.ok W) (f : X.space.abc → Mor X.space.port W)
    (hf : ∀ i, E.canvas.allows (f i) 0)
    (m : Mat X.space Y.space) (n : Mat (replacePort X W).space Y.space)
    (h : ∀ i j, m i j = f i ≫ₐ n i j) :
    E.tariff.p H ⟨X,Y,m⟩ ≤ E.tariff.p H ⟨replacePort X W,Y,n⟩ := by
  classical
  let d : Mat X.space (replacePort X W).space :=
    fun i j => if (i = j) then f i else 0
  have ne {i j} (h : d i j ≠ 0) : i = j := by
    by_contra bad
    exact h (ite_eq_right bad)
  have hg : (replacePort X W).Good := ⟨hw,hx.state⟩
  have w : Strand X (replacePort X W) d := by
    apply Strand.make (f := d) e.canvas hx hg
      (fun _ _ _ a b => (ne a).symm.trans (ne b))
      (fun _ _ _ a b => (ne a).trans (ne b).symm)
    · intro i j a
      obtain rfl := ne a
      change E.canvas.allows (if i = i then _ else _) (X.score i - X.score i)
      simpa using hf i
    · intro I _ l r g
      have : l = r := funext fun i => ne (g i)
      rw [this]; rfl
  have eq : m = d ≫ₛ n := by
    funext i j
    rw [h, Mat.seq, Finset.sum_eq_single i]
    · rw [show d i i = f i from ite_eq_left rfl]
    · intro k _ hk
      rw [show d i k = 0 from ite_eq_right (Ne.symm hk)]
      simp
    · simp
  have w' := e.lawful.pre hx hg hy w.weave n hH
  have toll : E.tariff.toll 1 = 0 := by simp [tariff, Scene.tariff]
  erw [← eq, toll, EReal.coe_zero, add_zero] at w'
  exact w'

end

namespace Kit

variable (Y : Panel E.canvas) (k : Kit g Y.space)

/-- The kit's bill in the template model. -/
@[instance_reducible] def recipe (H : ℝ) : Bill E.q E.I where
  W := g.W
  Z := Y.space.port
  height := H
  L := k.X.abc × Y.space.abc
  Tag := k.X.abc
  Color := Bool
  ctrl := Prod.fst
  color := k.color
  score := k.score
  prints
    | true => g.prints
    | false => fun _ => {aid _}
  Y z := (k.stamp z).val.pull Prod.fst * (E.q.vert H (E.q.window' Y)).pull Prod.snd
  arrow i := k.foot i.1 i.2

variable {Y k}

lemma valid_recipe [Literal.Helpers] (e : E.Good) (hy : Y.Good)
    (h : k.Valid T U) (hH : 0 < H) :
    (recipe Y k H).Valid E.cash T U where
  height := hH.le
  target := hy.port
  score := h.harmonic
  shows
    | true => h.shows
    | false => .id _
  informed := (h.informed_panel.pull e.tuned.law (Prod.fst : _ × Y.space.abc → _)).mul
    (.const e.tuned.law ((E.q.vert H (E.q.window' Y)).pull Prod.snd)) e.tuned.law

/-- Block with this kit's apron. -/
@[instance_reducible] def block (Y : Panel E.canvas) (k : Kit g Y.space)
    (z : Ground p) (x : Mor g.port g.port) : Block E.canvas :=
  ⟨k.panel z, Y, k.fan x⟩

lemma token_price (e : E.Good) (hy : Y.Good) (h : k.Valid T U) (hH : 0 < H)
    (z : Ground p) (hx : (k.panel z).Good) (m : (recipe Y k H).Mix) (m0 : m false = aid _) :
    ((recipe Y k H).token z m).price = E.tariff.p H (block Y k z (m true)) := by
  let X := replacePort (k.panel z) g.port
  let n : Mat X.space Y.space := fun i j => m (k.color i) ≫ₐ k.foot i j
  have flag (i) : k.flag i (m true) = m (k.color i) := by
    unfold Kit.flag
    cases k.color i <;> simp [m0]
    rfl
  have eq (i j) : k.fan (m true) i j = k.toPort i ≫ₐ n i j := by rw [fan, flag]
  have eq' (i j) : n i j = k.back i ≫ₐ k.fan (m true) i j := by
    rw [eq, ← Mor.seq_assoc, h.retract]
    simp
  have same : E.tariff.p H (block Y k z (m true)) = E.tariff.p H ⟨X,Y,n⟩ :=
    le_antisymm (pre_le e hH hx hy (e.port g) k.toPort h.cheap _ _ eq)
      (pre_le (X := X) e hH ⟨e.port g,hx.state⟩ hy hx.port k.back h.cheap' _ _ eq')
  rw [same]
  change _ = (E.q.bill H ⟨X,Y,n⟩).price
  simp only [Scene.bill,Scene.window,Probe.pull_mul,Scene.pull_score, id_eq, Bill.token, recipe]
  rw [mul_right_comm, ← mul_assoc]
  rfl

lemma recipe_price (e : E.Good) (hy : Y.Good) {k : Kit g A} (h : k.Valid T U) (hH : 0 < H)
    (z : Ground p) (hx : (k.panel z).Good) (n : Mat A Y.space) :
    (recipe Y (k.post n) H).price z =
      ⨆ a ∈ k.ink z, E.tariff.apronPrice H Y n a := by
  let b := recipe Y (k.post n) H
  have eq (m : b.Mix) (m0 : m false = aid _) :
      (b.token z m).price = E.tariff.apronPrice H Y n (k.apron z (m true)) := by
    rw [token_price e hy (h.post n) hH z hx m m0, block, fan_post]
    rfl
  apply le_antisymm
  · refine iSup_le fun m => iSup_le fun hm => ?_
    rw [eq m (hm false)]
    exact le_iSup₂_of_le _ ⟨m true, hm true, rfl⟩ le_rfl
  · refine iSup₂_le ?_
    rintro _ ⟨x,hx,rfl⟩
    let m : b.Mix := fun (i : Bool) => if i then x else aid _
    refine le_iSup₂_of_le m ?_ (eq m rfl).ge
    rintro (_|_)
    · exact rfl
    · exact hx

lemma interpolate [Literal.Helpers] [BillInterpolation] (e : E.Good) (hy : Y.Good)
    (ht : T.Admissible) (hu : IsOpen U) (hs : U ⊆ T.region)
    {k : Kit g A} (h : k.Valid T U) (hH : 0 < H)
    (hx : ∀ z, pt z ∈ U → (k.panel z).Good)
    (n : Mat A Y.space) :
    let b := fun z => ⨆ a ∈ k.ink z, E.tariff.apronPrice H Y n a
    (∃ lo hi : ℝ, ∀ z, pt z ∈ U → b z ∈ Icc (lo : EReal) (hi : EReal)) →
    WPSHOn U (fun z => (b z).toReal) := by
  rintro b ⟨lo,hi,bd⟩
  have real (z) (hz : pt z ∈ U) : ((b z).toReal : EReal) = b z :=
    EReal.coe_toReal ((bd z hz).2.trans_lt (by simp)).ne
      (lt_of_lt_of_le (by simp) (bd z hz).1).ne'
  apply BillInterpolation.interpolate e.tuned ht hu hs (valid_recipe e hy (h.post n) hH) ⊥
  · intro z hz
    rw [max_eq_right bot_le, recipe_price e hy h hH z (hx z hz)]
    exact real z hz
  · intro x hx
    refine ⟨max (-lo) hi, ?_⟩
    have : ∀ᶠ z in x.cn, pt z ∈ U := Filter.preimage_mem_comap (hu.mem_nhds hx)
    filter_upwards [this] with z hz
    have hlo : lo ≤ (b z).toReal := EReal.coe_le_coe_iff.mp (by rw [real z hz]; exact (bd z hz).1)
    exact abs_le.mpr ⟨by grind, le_max_of_le_right
      (EReal.coe_le_coe_iff.mp (by rw [real z hz]; exact (bd z hz).2))⟩

end Kit

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.CameraEye
