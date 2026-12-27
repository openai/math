module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.SailBand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coefficient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Manifest

/-!
# Local formulas for star operations on high sections

Each `Sail` certificate gives a section formula for a family in an axis
window. When the caps pay the stated cost, its `onE` field identifies
the action on slots at high indices.

* `sail_go`, `sail_reset`, `sail_payload`, `sail_unary`.
* `sail_bare`: when layout words agree, switch can equally use the
  unshifted restriction as nominal formula.
* `sail_restrict`, `sail_scalar`.

Use `(hx.sail_go hy hs).onE pay` at paid caps. Or the direct `onE_*`
lemmas below.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WX.Pose.Lays

open P2 SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context} {W : WX C} [Nonempty W.α]
variable {p q : W.Pose}

variable {X Y : W.α → Ribbon}
variable (hx : p.Lays X) (hy : q.Lays Y)

theorem sail_go (hs : ∀ i, (X i).Switch (Y i)) :
    hx.Sail hy (fun i => .switch (X i) (Y i))
      (fun i => Ribbon.res C (X i) (Y i))
      (hx.goSat hy (fun i => (hs i).star)) := by
  exact (hx.produce_go hy hs).sail

theorem sail_bare (hs : ∀ i, (X i).Switch (Y i)) (w : hx.box.w = hy.box.w) :
    hx.Sail hy (fun i => .switch (X i) (Y i))
      (fun i => Ribbon.res C (X i) (Y i))
      (hx.resSat hy (fun i => (hs i).star) w) := by
  exact (hx.sail_go hy hs).heq (hx.charge_zero hy w) (hx.bare_heq hy w hs)

abbrev resetSat (v : W.Plc) (h : ∀ i, (X i).Reset (Y i) (v i)) :=
  hx.resSat hy (fun i => (h i).star.le) (hx.w_eq hy (fun i => (h i).word))

theorem sail_reset (v : W.Plc) (h : ∀ i, (X i).Reset (Y i) (v i)) :
    hx.Sail hy (fun i => .reset (X i) (Y i) (v i))
      (fun i => Ribbon.res C (X i) (Y i))
      (hx.resetSat hy v h) := by
  exact (hx.produce_reset hy v h).sail

abbrev restrictSat (h : ∀ i, (X i).Restrict (Y i)) :=
  hx.resSat hy (fun i => (h i).star) (hx.w_eq hy (fun i => (h i).word))

lemma sail_restrict (h : ∀ i, (X i).Restrict (Y i)) :
    hx.Sail hy (fun _ => .free) (fun i => Ribbon.res C (X i) (Y i))
      (hx.restrictSat hy h) :=
  (hx.sail_bare hy (fun i => (h i).switch) (hx.w_eq hy (fun i => (h i).word))).restrict W.funded_free
    fun pay i => (Ribbon.pays_same (h i).root).mpr (pay i)

variable {a b : W.Cap}

lemma onE_go (hs : ∀ i, (X i).Switch (Y i))
    (pay : ∀ i, (X i).Pays (Y i) (a i) (b i)) :
    hx.OnE hy a b (fun i => Ribbon.res C (X i) (Y i))
      (hx.sailE hy (hx.goSat hy (fun i => (hs i).star)) a b) :=
  (hx.sail_go hy hs).onE pay

lemma onE_reset (v : W.Plc) (h : ∀ i, (X i).Reset (Y i) (v i))
    (pay : ∀ i, ((X i).resetShift (Y i) (v i)).pay (a i) ≤ b i) :
    hx.OnE hy a b (fun i => Ribbon.res C (X i) (Y i))
      (hx.sailE hy (hx.resetSat hy v h) a b) :=
  (hx.sail_reset hy v h).onE pay

lemma onE_restrict (h : ∀ i, (X i).Restrict (Y i)) (le : a ≤ b) :
    hx.OnE hy a b (fun i => Ribbon.res C (X i) (Y i))
      ((hx.restrictSat hy h).Γ.app (hx.top a) (hy.top b)
        (by rw [add_zero]; exact sub_nonneg.mp (hx.restrict_gain hy h le))) :=
  (hx.sail_restrict hy h).onE_of_le (a := a) (b := b) le
    (by rw [add_zero]; exact sub_nonneg.mp (hx.restrict_gain hy h le))

section Scalar

variable (sx : p.Lays (fun i => (X i).tag 1))
variable (sy : q.Lays (fun i => (Y i).tag 1))
variable (le : ∀ i, (X i).star ≤ (Y i).star)
variable (base : ∀ i, (X i).base ≤ (Y i).base)

omit [Nonempty W.α] in
lemma scalar_w : sx.box.w = fun _ => 1 := rfl

include le base

lemma sail_scalar :
    sx.Sail sy (fun i => .switch ((X i).tag 1) ((Y i).tag 1))
      (fun i => Ribbon.res C ((X i).tag 1) ((Y i).tag 1))
      (sx.resSat sy le (sx.scalar_w.trans sy.scalar_w.symm)) :=
  sx.sail_bare sy (fun i => .scalar (le i) (base i)) (sx.scalar_w.trans sy.scalar_w.symm)


lemma onE_scalar (pay : ∀ i v, (X i).star.Buys (Y i).star v (a i v) (b i v)) :
    sx.OnE sy a b (fun i => Ribbon.res C ((X i).tag 1) ((Y i).tag 1))
      (sx.sailE sy (sx.resSat sy le (sx.scalar_w.trans sy.scalar_w.symm)) a b) :=
  (sx.sail_scalar sy le base).onE fun i v =>
    show (X i).star.Buys (Y i).star v (a i v) (b i v - 0) by simpa using pay i v

end Scalar

section Coefficient

variable {x y : W.α → Wrd Unit}
variable (tx : p.Lays (fun i => (X i).tag (x i)))
variable (ty : p.Lays (fun i => (X i).tag (y i)))
variable {f : ∀ i, Matrix (y i).ι (x i).ι ℤ}

-- uniformity (nonempty window)
/-- Unary, locally working in the station (and globally at each point). -/
theorem sail_payload {W : WX C} [Nonempty W.α] {p : W.Pose} {X : W.α → Ribbon}
    {x y : W.α → Wrd Unit}
    (tx : p.Lays (fun i => (X i).tag (x i)))
    (ty : p.Lays (fun i => (X i).tag (y i)))
    {f : ∀ i, Matrix (y i).ι (x i).ι ℤ}
    (hf : ∀ i, Wrd.Unary (x i) (y i) (f i))
    (loc : W.station.Works .glob 0 (p.unary f)) :
    tx.Sail ty (fun _ => .free)
      (fun i => Ribbon.paint C ((X i).tag (x i)) ((X i).tag (y i)) (f i))
      (tx.unarySat ty f) := by
  exact (tx.produce_unary ty hf loc).sail

variable (light : W.b.Light)
variable (hf : Wrd.UnaryCtrl W.b.u x y f)
omit [Nonempty W.α] in
lemma unary_top (le : a ≤ b) :
    tx.top a + 0 ≤ ty.top b := by
  rw [add_zero]
  exact tx.top_mono le

include light hf

lemma sail_unary :
    tx.Sail ty (fun _ => .free)
      (fun i => Ribbon.paint C ((X i).tag (x i)) ((X i).tag (y i)) (f i))
      (tx.unarySat ty f) :=
  tx.sail_payload ty hf.unary (hf.works light _)

lemma sail_arrow (e : ∀ i, (x i).coeff.IsEquivariant (y i).coeff (f i)) :
    tx.Sail ty (fun _ => .free)
      (fun i => Ribbon.arrow C ((X i).tag (x i)) ((X i).tag (y i)) (f i))
      (tx.unarySat ty f) :=
  (tx.sail_unary ty light hf).congr fun i => Ribbon.paint_eq_arrow rfl (e i)

lemma onE_unary (le : a ≤ b) :
    tx.OnE ty a b (fun i => Ribbon.paint C ((X i).tag (x i)) ((X i).tag (y i)) (f i))
      ((tx.unarySat ty f).Γ.app _ _ (tx.unary_top ty le)) :=
  (tx.sail_unary ty light hf).onE_of_le le (tx.unary_top ty le)

end Coefficient
end BSD.P4.WX.Pose.Lays

namespace BSD.P4.WX.Pose.Lays

open P2 SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context} {W : WX C}
variable {X Y : W.α → Ribbon} {p q : W.Pose}

theorem Sail.exists_onB
    {hx : p.Lays X} {hy : q.Lays Y} {d r m} {f : Sat hx.sys hy.sys d}
    (h : hx.Sail hy r m f)
    {v k l k' l'}
    (start : W.DepthPay r v k k') (stop : W.DepthPay r v l l') :
    ∃ g, hx.OnB hy v k l k' l' (fun i => (m i).localMap (v i)) g :=
  h.exists_onB_aux stop start

variable [Nonempty W.α] (hx : p.Lays X) (hy : q.Lays Y)

lemma exists_onB_reset_away
    (w : W.Plc) (h : ∀ i, (X i).Reset (Y i) (w i))
    (v : W.Plc) (away : ∀ i, v i ≠ w i)
    (k l : W.Depth) :
    ∃ g, hx.OnB hy v k l k l
      (fun i => (Ribbon.res C (X i) (Y i)).localMap (v i)) g := by
  have pay (k : W.Depth) : W.DepthPay (fun i => .reset (X i) (Y i) (w i)) v k k := by
    intro i
    change (X i).resetShift (Y i) (w i) (v i) (-(k i)) ≤ -(k i)
    rw [Ribbon.resetShift_away _ _ (away i)]
    exact le_rfl
  exact (hx.sail_reset hy w h).exists_onB (pay k) (pay l)

end BSD.P4.WX.Pose.Lays

end OAI.NumberTheory.BirchSwinnertonDyer
