module
public import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Readout
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Local
import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Sample
import OAI.NumberTheory.BSD.RADCOM.C14.Fee.Price

/-!
# Readout

Detection via the sample and submodularity.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Detect
open Sheet OAI.NumberTheory.HeckeWeil.AR

section

variable {W : Coh} {v : W.Place} {h : ℝ}
variable {Λ : Type} [Fintype Λ] {Z : Sector W Λ}

structure Low (Z : Sector W Λ) (v : W.Place) (h : ℝ) (A : W.C.Ob)
    (X : Λ → W.G.Back.Cut) (r : ℝ) : Prop where
  panel : Z.Panel v h A
  reg (i) : W.Regular A (X i)
  le : Z.price v h A X ≤ r

variable [W.Strict] [W.Metric] [W.TensorCompat]
variable [BackAPI] [Coh.BackLocal]

namespace Low

variable {A B : W.C.Ob} {X Y : Λ → W.G.Back.Cut} {r s : ℝ}

theorem inf (x : Low Z v h A X r) (y : Low Z v h A Y s) :
    Low Z v h A (fun i => X i ⊓ Y i) (r+s) where
  panel := x.panel
  reg i := (x.reg i).inf (y.reg i)
  le := (le_add_of_nonneg_right
      (x.panel.price_nonneg (fun i => (x.reg i).sup (y.reg i)))).trans
    ((x.panel.price_submod x.reg y.reg).trans (add_le_add x.le y.le))

theorem sup (x : Low Z v h A X r) (y : Low Z v h A Y s) :
    Low Z v h A (fun i => X i ⊔ Y i) (r+s) where
  panel := x.panel
  reg i := (x.reg i).sup (y.reg i)
  le := (le_add_of_nonneg_left
      (x.panel.price_nonneg (fun i => (x.reg i).inf (y.reg i)))).trans
    ((x.panel.price_submod x.reg y.reg).trans (add_le_add x.le y.le))

theorem map (x : Low Z v h A X r) {f} (t : f :ₒ A.back ⟶ A.back) (iso : f.Iso) :
    Low Z v h A (fun i => (W.Harr f).map (X i)) r where
  panel := x.panel
  reg i := (x.reg i).map x.panel.bundle t
  le := (x.panel.price_map x.reg t iso).trans_le x.le

theorem const (p : Z.Panel v h A) {U} (x : W.Regular A U) (k : W.fee h A U ≤ r) :
    Low Z v h A (fun _ => U) (2*r) where
  panel := p
  reg _ := x
  le := (p.price_const x).trans (mul_le_mul_of_nonneg_left k (by norm_num))

theorem rr (x : Low Z v h A X r) (b : W.Register B) :
    Low Z v h (A*B) (fun i => X i * (W.H B).full) r where
  panel := x.panel.rr b
  reg i := (x.reg i).mul b.bundle.regular_full
  le := (x.panel.price_rr x.reg b).trans_le x.le

theorem ll (x : Low Z v h A X r) (b : W.Register B) :
    Low Z v h (B*A) (fun i => (W.H B).full * X i) r where
  panel := x.panel.ll b
  reg i := b.bundle.regular_full.mul (x.reg i)
  le := (x.panel.price_ll x.reg b).trans_le x.le

theorem mul (x : Low Z v h A X r) (y : Low Z v h B Y s) :
    Low Z v h (A*B) (fun i => X i * Y i) (r+s) := by
  simpa only [Cut.exchange (x.reg _).le (y.reg _).le] using
    (x.rr y.panel.register).inf (y.ll x.panel.register)

variable {I : Type} (P : Λ → I → W.G.Back.Cut)

theorem sup_set (p : Z.Panel v h A) (x : ∀ i, Low Z v h A (fun k => P k i) r)
    (D : Finset I) :
    Low Z v h A (fun k => D.sup (P k)) (D.card*r) := by
  induction D using Finset.cons_induction_on with
  | empty =>
    simp only [Finset.sup_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact ⟨p, fun _ => p.bundle.regular_bot, p.price_bot.le⟩
  | cons i D _ ih =>
    simp only [Finset.sup_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one]
    rw [add_comm, add_mul, one_mul]
    exact (x i).sup ih

theorem inf_set (x : ∀ i, Low Z v h A (fun k => P k i) r)
    {D : Finset I} (ne : D.Nonempty) :
    Low Z v h A (fun k => D.inf' ne (P k)) (D.card*r) := by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton i => simpa using x i
  | cons i D _ h ih =>
    simp only [Finset.inf'_cons h, Finset.card_cons, Nat.cast_add, Nat.cast_one]
    rw [add_comm, add_mul, one_mul]
    exact (x i).inf ih

end Low

namespace Setup

variable {I : Type} [Fintype I] [Nonempty I] {ray : I → ℤ}
variable {G : Type} [AddCommGroup G] {η w ε : ℝ}
variable (d : Setup W ray G η w)
variable (t : Λ → G)

theorem low
    (p : Z.Panel v h d.M.B)
    (jets : ∀ g, W.fee h d.L.Y (d.L.jet g) ≤ ε)
    (foot : W.fee h d.pair d.F ≤ ε)
    (shifts : ∀ i, Z.price v h d.M.B (fun k => d.M.X (ray i • t k)) ≤ ε)
    (S : Finset G) :
    Low Z v h d.whole (fun k => d.hit S (t k))
      (Fintype.card I * (S.card * (ε + 2*ε)) + 2*ε) := by
  have sh := (Low.const (p.extend d.pair_ok) d.contrast.regular foot).rr d.lens.snd
  refine Low.sup
    (Low.inf_set (fun k => d.beam S (t k)) ?_ Finset.univ_nonempty) sh
  intro i
  refine Low.sup_set (fun k g => d.cell (t k) g i) (p.extend d.whole_ok) ?_ S
  intro g
  have jt := Low.const (p.extend d.lens.snd) (d.lens.jet g) (jets g)
  have move : Low Z v h d.M.B (fun k => d.M.X (ray i • t k)) ε :=
    ⟨p, fun _ => d.motion.regular _, shifts i⟩
  obtain ⟨f,hf,iso,map⟩ := d.motion.orbit (d.u + ray i • g)
  have x := move.map hf iso
  simp only [map, add_assoc, ← smul_add, add_comm g] at x
  exact (x.rr d.lens.fst).mul jt

variable [Nonempty Λ] [Finite G]

theorem read [EchoTheory] {δ τ β : ℝ}
    (he : 0 < η) (hw : 0 < w) (hd : 0 < δ)
    (hb : β = η*w/2) (ht : 0 < τ) (tiny : τ < β/2) (tiny' : τ < δ*β/4)
    (pos : 0 < ε) (bound : Fintype.card I * ((Fintype.card I / β) * (ε + 2*ε)) + 2*ε < τ)
    (p : Z.Panel v h d.M.B)
    (jets : ∀ g, W.fee h d.L.Y (d.L.jet g) ≤ ε)
    (foot : W.fee h d.pair d.F ≤ ε)
    (shifts : ∀ i, Z.price v h d.M.B (fun k => d.M.X (ray i • t k)) ≤ ε) :
    Echo v h (d.L.Y * Z.E) (Z.sum fun k => d.L.pocket (t k)) (δ*h) := by
  obtain ⟨S,small,gain⟩ := d.sample he hw
  rw [← hb] at small gain
  have bp : 0 < β := hb.symm ▸ by positivity
  let R := fun k => d.hit S (t k)
  have ok (k) : R k ≤ (W.H d.whole).full := d.hit_full S (t k)
  have b := d.lens.snd.mul p.even.register
  have c : W.BHost (d.pair * (d.L.Y * Z.E)) (Z.sum R) :=
    ⟨(d.pair_ok.mul b).bundle, by rw [← mul_assoc]; exact p.even.sum_le ok⟩
  refine (EchoTheory.rules p.rate.normal p.rate.tpos).project d.pair_ok b
    d.contrast.regular c ⟨b.bundle, p.even.sum_le fun _ => d.lens.pocket _⟩
    ?_ bp hd ht tiny tiny' ?_ ?_ ?_
  · rw [W.H_mul d.L.Y, Ob.id_mul, ← mul_assoc, Z.mul_sum, p.even.map_sum]
    · exact Z.sum_mono fun k => d.support S (t k)
    · intro k
      rw [Arr.src_mul, Ob.src_id, Ob.src_proj, ← W.H_mul]
      exact ok k
  · rw [p.even.len_sum_avg ok, ← mul_assoc d.pair, W.r_mul (d.pair * _) _,
      W.r_mul d.L.Y, ← mul_assoc, ← mul_assoc, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ p.even.pos.le
    simpa using (Finset.expect_le_expect (fun k (_ : k ∈ Finset.univ) => gain (t k)))
  · exact foot.trans (le_trans ((show ε ≤ 2*ε by linarith).trans
      (le_add_of_nonneg_left (by positivity))) bound.le)
  · have x := d.low t p jets foot shifts S
    rw [← mul_assoc d.pair]
    refine ((x.panel.liftPrice_le_price x.reg).trans x.le).trans_lt (lt_of_le_of_lt ?_ bound)
    gcongr

end Setup

end

public theorem readout [BackAPI] [Coh.BackLocal] [EchoTheory] : Readout := by
  constructor
  intro I _ _ ray η w δ he hw hd
  let β := η*w/2
  have bp : 0 < β := by unfold β; positivity
  obtain ⟨τ,ht,tiny⟩ := exists_between
    (show (0 : ℝ) < min (β/2) (δ*β/4) by positivity)
  obtain ⟨ta,tb⟩ := lt_min_iff.mp tiny
  let K : ℝ := Fintype.card I * (Fintype.card I / β) * 3 + 2
  have kp : 0 < K := by unfold K; positivity
  obtain ⟨ε,pos,small⟩ := exists_between (div_pos ht kp)
  rw [lt_div_iff₀ kp] at small
  refine ⟨ε,pos,?_⟩
  intro W _ _ _ v h n hh G Λ _ _ _ _ L M F Z t lens motion contrast even here jets foot shifts
  obtain ⟨u,gain⟩ := contrast.visible
  let d : Setup W ray G η w := ⟨L,M,F,lens,motion,contrast,u,gain⟩
  exact d.read t he hw hd (β := β) rfl ht ta tb pos
    ((show _ = ε * K by unfold K; ring).trans_lt small)
    ⟨⟨n,hh,motion.register⟩,even,here⟩ jets foot shifts

end OAI.NumberTheory.BSD.RADCOM.C14.Detect
