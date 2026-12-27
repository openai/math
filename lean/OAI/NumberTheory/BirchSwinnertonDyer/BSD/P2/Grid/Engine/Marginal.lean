module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.RoofEquiv
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Engine.Band
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Table
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Engine.Sharp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Homogeneous.Bill

/-!
# Local scores and operator bills

Rectangle table for the one-marker score. In particular `band` is
the limit of the staircases read from this table, thus matchable
with any other rectangle table of the same shape.

We'll use the resulting score as one leaf in a comparison with
reference filtrations. Also develop bills for transport of
expressions: degree a nonnegative rational marker share, fee for
use of H-width, leaves requiring wire or band transport estimates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid

open _root_.CategoryTheory CategoryTheory Subobject SharedCat

universe v u

namespace Engine
open Chassis

variable {K : Type} [Fintype K] {pens : K → Pencil}
  {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C] {X Y : C}
  (G : Engine pens X)

variable [DecidableEq K] [SubobjectComplete C] [SubobjectUpper C]
  {F : Level} (L : Site F pens) (k : K) {a : K → ℚ} {d e : ℚ} {p : Pole} {w : Weight}
  {s t c : ℝ}

omit [Fintype K] [DecidableEq K] in
private lemma part (d : Line (a k)) : Part k a d.val (a k-d.val) :=
  ⟨d.property.1, sub_nonneg.mpr d.property.2, add_sub_cancel _ _⟩

/-- Right slab after the width d. -/
def right (a : K → ℚ) (d : ℚ) := G.run L k (G.U L k) d a 0

/-- Ask depth in the width-d prefix. -/
def rectangle (a : K → ℚ) (d : ℚ) (z : ℝ) :=
  G.right L k a d ⊔ G.D L.S a z

omit [SubobjectUpper C] in
lemma right_le (hd : 0 ≤ d) : G.right L k a d ≤ G.D L.S a 0 :=
  (path_U ..).le hd

omit [SubobjectUpper C] in
lemma right_anti (hd : 0 ≤ d) (h : d ≤ e) : G.right L k a e ≤ G.right L k a d :=
  (path_U ..).anti hd h

omit [SubobjectUpper C] in
lemma rect_le (hd : 0 ≤ d) : G.rectangle L k a d t ≤ G.D L.S a 0 :=
  sup_le (G.right_le L k hd) G.D_bot₀

lemma band_rect (d : Line (a k)) :
    G.band L (.single k w) a t ≤ G.rectangle L k a d (t-w.val*d.val) := by
  have p := part k d
  refine ((G.checked L (.single k w)).split p t (t-w.val*d.val)).trans
    (sup_le (sup_le ?_ ?_) le_sup_right)
  · exact le_sup_of_le_left <| Op.mono _ (G.band₀ ..)
  exact le_sup_of_le_right <| (Op.mono _ (G.band_D ..)).trans (by
    rw [Tilt.single_cap,p.swap.sub_eq]
    exact (G.shift_E L k p.he).cut ..)

lemma chunk (d : Line (a k)) (h : t-w.val*d.val ≤ s) :
    G.right L k a d ⊓ G.D L.S a s ≤ G.band L (.single k w) a t := by
  rw [right,run,Op.act,←push_inf_pull]
  refine le_trans ?_ (G.gen_band L (.single k w) (mark_nonneg k d.property.1))
  rw [gen,Us_mark,Tilt.cap_mark,Tilt.single_self]
  exact push_mono _ (((inf_le_inf_left _ (pull_mono _ le_sup_left)).trans
    (G.reflect_U L (part k d) 0 s)).trans (G.D_anti h))

omit [SubobjectUpper C] in
lemma right_end (a) : G.right L k a (a k) = ⊥ := by
  simp [right,run,G.D_empty (a := a-mark k (a k)) (fun h ↦ by simpa using h k)]

private lemma modular {α : Type*} [Lattice α] [IsModularLattice α]
    {a b x y c z : α} (le : b ≤ a) (le' : x ≤ y)
    (chunk : a ⊓ y ≤ c) (h : z ≤ a ⊔ (x ⊓ c)) (hz : z ≤ b ⊔ y) :
    z ≤ b ⊔ (y ⊓ c) := by
  refine (le_inf hz h).trans ?_
  have p : x ⊓ c ≤ y := inf_le_left.trans le'
  rw [sup_inf_assoc_of_le _ (le.trans le_sup_left), ← inf_sup_assoc_of_le _ p, inf_comm y a]
  exact sup_le_sup_left (sup_le (le_inf inf_le_right chunk) (le_inf p inf_le_right)) _

lemma le_band_of_rect {R : Subobject X} (ha : 0 ≤ a k)
    (h : ∀ d : Line (a k), R ≤ G.rectangle L k a d (t-w.val*d.val)) :
    R ≤ G.band L (.single k w) a t := by
  refine G.band_left L (.single k w) fun u hu ↦ ?_
  obtain ⟨δ,hδ,small⟩ := exists_rat_btwn (sub_pos.mpr hu)
  have δp : 0 < δ := by exact_mod_cast hδ
  let s (d : Line (a k)) := t-w.val*d.val
  let B := G.band L (.single k w) a u
  have go (n : ℕ) (d : Line (a k)) (l : d.val ≤ n*δ) :
      R ≤ G.right L k a d ⊔ (G.D L.S a (s d) ⊓ B) := by
    induction n generalizing d with
    | zero =>
      apply le_sup_of_le_left
      simp only [Nat.cast_zero,zero_mul] at l
      have e : G.right L k a d = G.D L.S a 0 := by
        rw [right,l.antisymm d.property.1]
        simp [run]
      exact (h d).trans ((G.rect_le L k d.property.1).trans e.ge)
    | succ n ih =>
      let b : Line (a k) := ⟨min d (n*δ : ℚ),le_min d.property.1 (by positivity),
        (min_le_left ..).trans d.property.2⟩
      have bd := show b.val ≤ d.val from min_le_left ..
      refine modular (G.right_anti L k b.property.1 bd) (G.D_anti ?_) (G.chunk L k b ?_)
        (ih b (min_le_right ..)) (h d)
      · unfold s; have := w.property.1; gcongr
      · have gap : d.val-b.val ≤ δ := by
          rw [Nat.cast_succ] at l
          simp only [b]; rcases min_choice d.val (n*δ) with v|v <;> rw [v] <;> linarith
        have g : (d.val:ℝ) - b.val ≤ δ := by exact_mod_cast gap
        unfold s; linarith [mul_le_mul_of_nonneg_left g w.property.1.le,
          mul_le_mul_of_nonneg_right w.property.2.le hδ.le]
  obtain ⟨n,hn⟩ := exists_nat_gt (a k/δ)
  have r := go n ⟨a k,ha,le_rfl⟩ ((div_lt_iff₀ δp).mp hn).le
  rw [right_end,bot_sup_eq] at r
  exact r.trans inf_le_right

lemma cost_rect (d : Line (a k)) (t) :
    (edefect (G.D L.S a 0) (G.rectangle L k a d t)).toReal =
      G.density * cross k a * d.val * L.S.mass * t⁺ := by
  have p := (part k d).swap
  have h := (G.partner L k).swap
  have e := Endpoint.generate h p 0 t
  rw [sup_assoc] at e
  rw [e.antisymm (sup_le (h.fst.le p.hd) (G.rect_le L k p.he)), rectangle,right,
    edefect_sup_of_le _ le_rfl,sup_comm,Endpoint.rank h p,Endpoint.vol,G.edefect_D]
  rw [posPart_zero,sub_zero,posPart_eq_self.mpr (posPart_nonneg t)]
  have n := G.density_nonneg
  have v := L.S.mass_pos
  rw [ENNReal.toReal_ofReal (mul_nonneg
    (mul_nonneg (mul_nonneg n (area_nonneg _)) v.le) (posPart_nonneg _)),area_sub p.le,
    Rat.cast_sub]
  ring

omit [SubobjectUpper C] in
def test (p : Pole) (a : K → ℚ) (w : Weight) (d : Line (a k)) (t : ℝ) :
    UnderRoof (G.roof p a) :=
  ⟨G.W p a ⊓ G.rectangle L k a d (w.val*t), show _ ≤ G.W p a from inf_le_left⟩

variable (hLow : Low p) (ad : L.Admits p w c)

include hLow ad in
omit [DecidableEq K] in
lemma fill_wire (a) :
    G.W p a ⊔ G.D L.S a (w.val*c) = G.D L.S a 0 :=
  G.W_sup_D le_rfl hLow ad.touch (mul_pos w.property.1 ad.pos).le
    (by rw [sub_zero,mul_comm]; exact ad.fits)

omit [SubobjectUpper C] in
lemma deep_rect (d : Line (a k)) (ht : t ≤ c) :
    G.D L.S a (w.val*c) ≤ G.rectangle L k a d (w.val*t) :=
  le_sup_of_le_right (G.D_anti (mul_le_mul_of_nonneg_left ht w.property.1.le))

lemma joint {α : Type*} [Lattice α] [IsModularLattice α] {w d x y : α}
    (dx : d ≤ x) (dy : d ≤ y)
    (lx : x ≤ w ⊔ d) :
    w ⊓ (x ⊔ y) ≤ (w ⊓ x) ⊔ (w ⊓ y) := by
  have le : x ⊔ y ≤ (w ⊓ x) ⊔ y := by
    apply sup_le _ le_sup_right
    refine le_trans ?_ (sup_le_sup_left dy _)
    rw [inf_comm,inf_sup_assoc_of_le _ dx]; exact le_inf le_rfl lx
  refine (inf_le_inf_left w le).trans ?_
  rw [sup_comm _ y,← inf_sup_assoc_of_le _ (inf_le_left : w ⊓ x ≤ w),sup_comm]

def table (hLow : Low p) (ad : L.Admits p w c) (a) :
    Table (UnderRoof (G.roof p a)) (a k) c
      (G.density * cross k a * L.S.mass * w.val) where
  test := G.test L k p a w
  nonneg := ad.pos.le
  anti {x y s t} _h h _ :=
    UnderRoof.le_iff.mpr (inf_le_inf_left _ <| sup_le_sup (G.right_anti L k x.property.1 _h)
      (G.D_anti (mul_le_mul_of_nonneg_left h w.property.1.le)))
  split {x y s t} _ h ht := UnderRoof.le_iff.mpr <| le_trans (inf_le_inf_left _
    (show _ ≤ _ from sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right)))
    (joint (G.deep_rect L k x ht) (G.deep_rect L k y (h.trans ht))
      ((G.rect_le L k x.property.1).trans (G.fill_wire L hLow ad a).ge))
  cost d {t} ht := by
    rw [UnderRoof.size_eq,UnderRoof.size_eq]
    let R := G.rectangle L k a d (w.val*t)
    change rsize (G.W p a) - rsize (G.W p a ⊓ R) = _
    have e := esize_inf_add_edefect (G.W p a) R
    have fin := ENNReal.add_ne_top.mp (e.trans_ne (G.W_fin p a))
    unfold rsize
    rw [← e,ENNReal.toReal_add fin.1 fin.2,add_sub_cancel_left,
      ← edefect_sup_of_le _ (G.deep_rect L k d ht),G.fill_wire L hLow ad,G.cost_rect]
    rw [show (w.val*t)⁺ = w.val*t⁺ by simp [posPart_def,mul_max_of_nonneg _ _ w.property.1.le]]
    ring

lemma table_cut (ha : 0 ≤ a k) (ht : t ≤ c) :
    (((G.table L k hLow ad a).score).level t).cut =
      G.W p a ⊓ G.band L (.single k w) a (w.val*t) := by
  rw [Table.level _ ht]
  have : Nonempty (Line (a k)) := ⟨⟨0, le_rfl,ha⟩⟩
  rw [UnderRoof.cut_iInf]
  change (⨅ d : Line (a k), G.W p a ⊓ G.rectangle L k a d (w.val*(t-d.val))) = _
  simp_rw [mul_sub]
  rw [← inf_iInf]
  congr 1
  exact le_antisymm (G.le_band_of_rect L k ha (fun _ ↦ iInf_le _ _))
    (le_iInf fun _ ↦ G.band_rect ..)

/-! ## Local expression leaves -/

open Homogeneous
open scoped NNRat

omit [DecidableEq K] in
inductive Atom (F : Level) (pens : K → Pencil) (p : Pole)
| pin (d : Pole) (hd : d.Valid F) (pos : 0 < d)
| spot (L : Site F pens) (k : K) {w : Weight} {c : ℝ} (ad : L.Admits p w c)

def view (hLow : Low p) (a) : Atom F pens p → Score (UnderRoof (G.roof p a))
  | .pin _ _ h => (G.well hLow a).score h
  | .spot L k ad => (G.table L k hLow ad a).score

lemma bounded_view (i : Atom F pens p) : (G.view hLow a i).Bounded := by
  cases i
  · exact Well.bounded _ _
  · exact Table.bounded _

def market (a : K → ℚ) : Market ℚ≥0 G.Op where
  mass := NNRat.castHom ℝ |>.toAddMonoidHom
  nonneg _ := NNRat.cast_nonneg _
  stack := max
  left := le_max_left
  right := le_max_right
  translate b b' c := (max_add_add_right b b' c)
  fits m b f := G.Cost f ((m:ℚ) • a) (b • Pole.H)
  zero := Cost.zero
  mono := Cost.raise
  add h h' := (h.raise (le_max_left ..)).add (h'.raise (le_max_right ..))
  mul h h' := by
    rw [NNRat.coe_add,add_smul,add_smul]
    exact h.mul h'

def pinGauge (a : K → ℚ) (d : Pole) (hd : 0 ≤ d) : Gauge (G.market a) where
  Pass m b z f := G.Cost f ((m:ℚ) • a) (b • Pole.H - z⁺ • d)
  fits h := h.mono le_rfl (sub_le_self _ (smul_nonneg (posPart_nonneg _) hd))
  zero := Cost.zero
  mono h hb hz := h.mono le_rfl (sub_le_sub
    (smul_le_smul_of_nonneg_right hb Pole.H_nonneg)
    (smul_le_smul_of_nonneg_right (max_le_max hz le_rfl) hd))
  add h h' := .add
    (h.mono le_rfl (sub_le_sub (smul_le_smul_of_nonneg_right (le_max_left ..) Pole.H_nonneg) le_rfl))
    (h'.mono le_rfl (sub_le_sub (smul_le_smul_of_nonneg_right (le_max_right ..) Pole.H_nonneg) le_rfl))
  mul h h' := by
    rw [NNRat.coe_add,add_smul,add_smul]
    refine (h.mul h').mono le_rfl ?_
    rw [sub_add_sub_comm,← add_smul _ _ d]
    refine sub_le_sub le_rfl (smul_le_smul_of_nonneg_right ?_ hd)
    exact max_le (add_le_add (le_posPart _) (le_posPart _))
      (add_nonneg (posPart_nonneg _) (posPart_nonneg _))


def spotGauge (a : K → ℚ) (w : Weight) (c : ℝ) : Gauge (G.market a) :=
  let cap := Gauge.const (G.market a) c
  { Pass := fun m b z f =>
      cap.Pass m b z f ∧ G.Gain L (.single k w) f ((m:ℚ) • a) (w.val*z)
    fits := fun h ↦ cap.fits h.1
    zero := ⟨cap.zero,Gain.zero _ _⟩
    mono := fun h hb hz => ⟨cap.mono h.1 hb hz,h.2.mono
      (mul_le_mul_of_nonneg_left hz w.property.1.le)⟩
    add := fun h h' => ⟨cap.add h.1 h'.1, fun _ _ ↦ Op.add_act_le (h.2 ..) (h'.2 ..)⟩
    mul := fun h h' => ⟨cap.mul h.1 h'.1,by
      rw [NNRat.coe_add,add_smul,mul_add]
      exact h.2.mul h'.2⟩ }

def meters (a : K → ℚ) : Atom F pens p → Gauge (G.market a)
  | .pin d _ h => G.pinGauge a d h.le
  | .spot L k (w := w) (c := c) _ => G.spotGauge L k a w c

variable {G} {f : G.Op} {m : ℚ≥0} {b z : ℝ}
lemma bill (h : G.Cost f ((m:ℚ) • a) (b • Pole.H)) (e : Term (Atom F pens p)) :
    Bill (G.meters a) e m b (m * low e) f := by
  refine Bill.basic h (fun i ↦ ?_) e
  cases i with
  | pin d _ _ =>
    change G.Cost ..
    simpa
  | spot L k ad =>
    refine ⟨⟨h,.inl (mul_nonneg (NNRat.cast_nonneg _) ad.pos.le)⟩,?_⟩
    rw [mul_zero]
    exact Gain.of_shift (h.shift (L.S.touch_H _))

variable [Length.Complete (LengthInf.Fin C)]

/-- Where a paid share lands. -/
lemma redeem {e : Term (Atom F pens p)} {c}
    (wide : Wide a) (hm : (m:ℚ) ≤ 1) (hb : b ≤ c) (h : Bill (G.meters a) e m b z f) :
    f.act (G.W (p + (-c) • Pole.H) ((1-(m:ℚ)) • a)) ≤
      ((e.eval (G.view hLow a)).level ((1-m) * low e + z)).cut := by
  have hm' : (m:ℝ) ≤ 1 := by exact_mod_cast hm
  have hr := sub_nonneg.mpr hm'

  have ea : (1-(m:ℚ)) • a + (m:ℚ) • a = a := by rw [← add_smul]; simp
  have ep : p + (-c) • Pole.H + c • Pole.H = p := by simp
  have land {b} {f : G.Op} (hb : b ≤ c) (hc : (G.market a).fits m b f) :
      f.act (G.W (p + (-c) • Pole.H) ((1-(m:ℚ)) • a)) ≤ G.W p a := by
    change G.Cost .. at hc
    simpa only [ea,ep] using (hc.raise hb) (p + (-c) • Pole.H) ((1-(m:ℚ)) • a)
  induction e generalizing f b z with
  | atom i =>
    rw [Term.eval,low,mul_zero,zero_add]
    rw [Bill.atom] at h
    cases i with
    | pin d hd hpos =>
      change _ ≤ G.W (p - z⁺ • d) a
      change G.Cost .. at h
      have got := h (p + (-c) • Pole.H) ((1-(m:ℚ)) • a)
      rw [ea,← add_sub_assoc] at got
      exact got.trans (G.W_mono (sub_le_sub
        ((add_le_add le_rfl (smul_le_smul_of_nonneg_right hb Pole.H_nonneg)).trans_eq ep)
        le_rfl) le_rfl)
    | @spot L k w _ ad =>
      obtain ⟨⟨hf,hz|rfl⟩,hg⟩ := h
      · rw [view,table_cut _ _ _ _ _ (wide k).le
          (hz.trans (mul_le_of_le_one_left ad.pos.le hm'))]
        refine le_inf (land hb hf) ?_
        refine (f.mono ((G.W_le_D (ad.touch.add_H (-c))).trans
          (G.D_band L (Tilt.single k w) _ _))).trans ?_
        simpa only [ea,zero_add] using hg ((1-(m:ℚ)) • a) 0
      simp
  | const s =>
    obtain ⟨hf,hz|rfl⟩ := Bill.const.mp h
    · change z ≤ m*s at hz
      rw [Term.eval,low,Score.level_const,_root_.ite_eq_left (by linarith)]
      exact land hb hf
    simp
  | inf e g i j =>
    rw [Bill.inf] at h
    rw [Term.eval,low,Score.level_inf]
    exact le_inf
      ((i hb h.1).trans (UnderRoof.le_iff.mp ((e.eval (G.view hLow a)).antitone (by
        gcongr; exact min_le_left ..))))
      ((j hb h.2).trans (UnderRoof.le_iff.mp ((g.eval (G.view hLow a)).antitone (by
        gcongr; exact min_le_right ..))))
  | shift e s i =>
    rw [Term.eval,low,Score.level_shift,
        show (1-(m:ℝ)) * (low e + s) + z - s = (1-(m:ℝ))*low e + (z-m*s) by ring]
    exact i hb (Bill.shift.mp h)
  | scale e s i =>
    rw [Term.eval,low]
    obtain hs|hs := lt_or_ge 0 s
    · rw [Score.level_scale _ hs, posPart_of_nonneg hs.le, mul_left_comm,
        add_div, mul_div_cancel_left₀ _ hs.ne']
      exact i hb ((Bill.scale hs).mp h)
    obtain ⟨hf,hz|rfl⟩ := Bill.const.mp ((Bill.scale_zero hs).mp h)
    · rw [mul_zero] at hz
      rw [Score.scale_of_nonpos _ hs,posPart_of_nonpos hs,zero_mul,mul_zero,zero_add]
      change _ ≤ ((Score.const 0 : Score (UnderRoof (G.roof p a))).level z).cut
      rw [Score.level_const,_root_.ite_eq_left hz]
      exact land hb hf
    simp
  | add _ _ i j =>
    rw [Bill.hull] at h
    rw [Term.eval,low,mul_add]
    induction h with
    | corner he hf hz =>
      exact (le_inf (i hb he) (j hb hf)).trans
        (UnderRoof.le_iff.mp (Score.inf_le_level_add (by linarith)))
    | split _ _ hs k l =>
      obtain ⟨hb,hb'⟩ := max_le_iff.mp (hs.trans hb)
      exact Op.add_act_le (k hb) (l hb')

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Engine
