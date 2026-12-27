module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample.Coded
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Program.Warm

/-!
# Panel readings
-/

@[expose] public section
noncomputable section

/-!
## Term registration

Code a family of generator programs whose positive-primitive
restriction presents the lattice term in each cloud. Compute volumes
of the whole generators.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Ad.Sample

open Flat H _root_.Filter Filter Topology
open scoped Classical

open H.Row H2 Pairing

variable {A B D : Slot} {p : Place} {ι : Type*}

section

variable {e : Env} [Live A]

structure Model (c : Corner → Cloud e A) (r : ℝ) (t : Term)
    (x : Program e (A+B)) : Prop where
  pp : x.PP A.own
  admit : (out x).Admitted
  eq : Cloud.ofProg (out x) = t.eval c r
  volume : x.v A.own = e.cash (t.total c r)

namespace Model

variable {c : Corner → Cloud e A} {r : ℝ} {t u : Term}
  {x : Program e (A+B)} {y : Program e (A+D)}

theorem vol (h : Model c r t x) :
    (out x).v A.own = e.cash (H2.vol (t.eval c r)) := by
  rw [← h.eq, Cloud.vol_ofProg h.admit]

theorem meet (h : Model c r t x) (k : Model c r u y) :
    Model c r (t.meet u) (meet x y) where
  pp := pp_meet h.pp k.pp
  admit := by rw [out_meet]; exact h.admit.inf k.admit
  eq := by rw [out_meet, Cloud.ofProg_inf h.admit k.admit, h.eq, k.eq, Term.eval]
  volume := by rw [v_meet h.pp k.pp, h.volume, k.volume, Term.total, map_add]

theorem join (h : Model c r t x) (k : Model c r u y) :
    Model c r (t.join u) (join x y) where
  pp := pp_join h.pp k.pp
  admit := by rw [out_join]; exact h.admit.sup k.admit
  eq := by rw [out_join, Cloud.ofProg_sup h.admit k.admit, h.eq, k.eq, Term.eval]
  volume := by
    rw [v_join h.pp k.pp, h.volume, k.volume, ← out_meet, (h.meet k).vol,
      Term.total, map_sub, map_add]

def pad (A : Slot) : Reindex A (A+0) := fun _ => (Equiv.sumEmpty ..).symm

theorem atom {x : Program e A} {j s} (a : x.Admitted)
    (hx : Cloud.ofProg x = (Term.atom j s).eval c r) :
    Model c r (.atom j s) (x.push ((pad A).mat ℂ)) := by
  have hout : out (x.push ((pad A).mat ℂ)) = x := Program.pull_push _ _ Mat.fst_inl
  exact {
    pp := a.pp.push (BasisChange.perm (pad A)).surj
    admit := by rw [hout]; exact a
    eq := by rw [hout,hx]
    volume := by rw [Program.v_perm a.pp, Term.total, ← hx, Cloud.vol_ofProg a]
  }

end Model
end

namespace Panel

theorem register {P : Panel p} {F : Frame ι} {C : ℝ}
    (h : P.Bounded F C) (v : F.Valid) (t : Term) :
    ∃ (B : Slot) (x : Family p (P.A + B)),
      (∀ i, (P.A + B).card i = t.rows * P.A.card i) ∧
      Coded F P.sheet x t.cols (t.cols * (1 + C * F.M) - 1) ∧
      ∀ d i, F.On d i → Model (P.point d) F.R t (x d) := by
  induction t with
  | atom j s =>
    have c := (Coded.seed F P.sheet).push (fun d => (P.u d j).change.mat) (h.affordable j)
      (fun d i hd => ⟨(P.u d j).change.surj, (h.realizes d i hd).agrees j⟩)
    refine ⟨0,_, ?_, ((c.slide v (s*F.R)).perm (Model.pad _)).mono ?_, ?_⟩
    · have zero i : (0:Slot).card i = 0 := Fintype.card_eq_zero
      simp [zero,Term.rows]
    · simp [Term.cols]
    intro d i hd
    have w := h.realizes d i hd
    have ready := (P.u d j).ready
    refine Model.atom ((w.admit.change ready).shift _) ?_
    rw [Cloud.ofProg_shift (w.admit.change ready), Cloud.ofProg_act w.admit ready,
      w.seed_eq, Term.eval]
    rfl
  | meet t u it iu =>
    obtain ⟨B,x,X,c,m⟩ := it
    obtain ⟨D,y,Y,a,n⟩ := iu
    refine ⟨_,_,?_, (c.meet a).mono ?_, fun d i hd => (m d i hd).meet (n d i hd)⟩
    · intro i
      rw [Term.rows,add_mul,← X,← Y]
      simp; omega
    · rw [Term.cols, Nat.cast_add]
      exact le_of_eq (by ring)
  | join t u it iu =>
    obtain ⟨B,x,X,c,m⟩ := it
    obtain ⟨D,y,Y,a,n⟩ := iu
    refine ⟨_,_,?_, (c.join a).mono ?_, fun d i hd => (m d i hd).join (n d i hd)⟩
    · intro i
      rw [Term.rows,Nat.sub_mul,add_mul,← X,← Y]
      simp; omega
    · rw [Term.cols, Nat.cast_add]
      exact le_of_eq (by ring)

end Panel
end BSD.Ad.Sample

/-!
## Coded row generators give readings
-/

namespace BSD.Ad.Sample

open Flat H _root_.Filter Filter Topology
open scoped Classical

open H.Row

variable {p : Place} {A B D : Slot} [Live A] [Live B]
  {ι : Type*} {F : Frame ι}

private def probe (S : p.Sheet D) (G : Mat B D Poly) (n : ℕ) : Probe where
  A := B n
  I := D n
  R := S.rack n
  G := G n

private theorem result {S : p.Sheet D} {G : Mat B D Poly} {d : Draw p}
    {x : Program d.ambient.env B} {v q : ℝ} (hq : q ≠ 0)
    (dim : ∀ n, B.dim n = q * A.dim n)
    (hx : x.PP A.own) (hv : x.v A.own = p.cash v)
    (g : Decodes d S G x) :
    (∀ᶠ n in p.u, (probe S G n).Full d.g (d.z n)) ∧
      Tendsto (fun n => (probe S G n).vol (d.P n) d.g (d.z n)) p.u (𝓝 (v / q)) := by
  obtain ⟨f,h,k,rfl⟩ := g
  constructor
  · filter_upwards [k] with n hn
    obtain ⟨N,e⟩ := h
    exact ⟨N n, show eval G d.g d.z n * N n = 1 by rw [← hn]; exact congrFun e n⟩
  rw [Program.v_gen _ hx.fits, RowData.value, Ambient.total_eq] at hv
  have w := (Place.tally_cash _ _).mp hv
  refine (w.div_const q).congr' ?_
  filter_upwards [k] with n hn
  simp only [Pi.mul_apply, dim, Shape.size_own]
  rw [div_div, mul_comm q, mul_div_cancel_left₀ _ (mul_ne_zero (A.dim_pos n).ne' hq)]
  exact congrArg ((d.P n).vol (S.rack n)) hn

private theorem ready (S : p.Sheet D) (G : Mat B D Poly) {K : SubNF}
    {q c : ℕ} (hq : 0 < q) (qc : q ≤ c) (rated : p.Rated A)
    (rows : ∀ n, B.card n = q * A.card n)
    (box : ∀ n, Nat.card (S.rack n).box.I = c * A.card n)
    {r L : ℝ} (a : Affordable p K G r)
    (hL : 4 * Real.log c + p.rate A / 2 + r < L) :
    ∀ᶠ n in p.u, (probe S G n).Ready K (p.lam n) L := by
  let X := probe S G
  have cq : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have cp : 0 < (c:ℝ) := by exact_mod_cast hq.trans_le qc
  have size n : Nat.card (X n).A = q * A.card n := by
    rw [Nat.card_eq_fintype_card]; exact rows _
  have small n : (X n).d = Real.log q + Real.log (A.dim n) := by
    rw [Probe.d,size,Nat.cast_mul]
    exact Real.log_mul (by positivity) (A.dim_pos n).ne'
  have big n : (X n).D = Real.log c + Real.log (A.dim n) := by
    change Real.log (Nat.card (S.rack n).box.I) = _
    rw [box,Nat.cast_mul]
    exact Real.log_mul cp.ne' (A.dim_pos n).ne'
  have h : Tendsto (fun n => p.lam n ^ 2 / 2 * (X n).D) p.u (𝓝 (p.rate A / 2)) := by
    have t := (((p.tendsto.pow 2).mul_const (Real.log c)).add rated.tendsto).div_const 2
    rw [zero_pow (by decide),zero_mul,zero_add] at t
    refine t.congr' (Eventually.of_forall fun n => ?_)
    simp only [Place.rateSeq,big]; ring
  filter_upwards [a, ((h.const_add (4 * Real.log c)).add_const r).eventually
    (ge_mem_nhds hL)] with n an hn
  rcases an with ⟨o,b,t,hb⟩
  change (X n).Ready ..
  refine ⟨b,⟨o,t,?_⟩,le_trans ?_ hn⟩
  · rw [size]
    exact (Nat.mul_le_mul_right _ qc).trans (box n).ge
  · exact add_le_add (add_le_add (by rw [big,small]; linarith only [Real.log_nonneg cq])
      le_rfl) hb

/-- Arithmetic readings for lattice term bills. -/
theorem readable (p : Place) (ι : Type*) : Readable p ι := by
  intro C hc t
  have cp : 1 ≤ (t.cols:ℝ) := by exact_mod_cast t.cols_pos
  have lp := Real.log_nonneg cp
  refine ⟨4 * Real.log t.cols + C / 2 + t.cols * (1+C), by positivity, ?_⟩
  intro F v P h
  obtain ⟨B,x,rows,code,m⟩ := P.register h v t
  obtain ⟨T,card,G,a,g⟩ := code
  have : Live (P.A + B) := ⟨fun _ => ⟨.inl (Classical.ofNonempty)⟩⟩
  refine ⟨probe (tagged P.sheet T) G, ready _ _ t.rows_pos t.rows_le h.rated rows ?_ a ?_, ?_⟩
  · intro n
    change Nat.card (T n × (P.sheet.rack n).box.I) = _
    rw [Nat.card_prod,h.slim,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    exact congrArg (· * P.A.card n) (card n)
  · linarith only [h.rate_le, le_mul_of_one_le_right lp v.height,
      le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ t.cols) v.height]
  · intro d i hd
    refine result (q := t.rows) (by exact_mod_cast t.rows_pos.ne') ?_
      (m d i hd).pp (m d i hd).volume (g d i hd)
    intro n; simp [Shape.dim,rows]

end BSD.Ad.Sample

end OAI.NumberTheory.BirchSwinnertonDyer
