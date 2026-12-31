module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Discard
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.EnvelopeAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.LawBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Tickets
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Place
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Time
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Feedback
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Desk.Width
import OAI.NumberTheory.Langlands.AbelRat

/-!
# Market rules

Rewiring, feedback, product, translation, diagonal.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Tensor (Format)
open scoped Ac
open Player

namespace ListedMarket

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H] {w : World I C H}
variable (lists : ListedMarket w)
include lists

variable {A B A' B' Z : Ports C} {L K : Type} [Finite L] [Finite K]
variable {F : Format (H × ℝ) L} {G : Format (H × ℝ) K}

lemma rewire (route : Routes w) {f a b}
    (hf : Allowed w.k.good A B F 0 f) (ha : Rewire A' A a) (hb : Rewire B B' b) :
    (market w).val A' B' F 0 (fun i => a.hom ≫ₐ f i ≫ₐ b.hom) =
    (market w).val A B F 0 f := by
  have p := lists.canonical hf
  have q := lists.canonical (hf.rewire ha hb)
  apply le_antisymm
  · apply q.le_of p
    intro _
    refine ((route ha hb.symm ?_).right _).attain
    intro l
    change (a.hom ≫ₐ _ ≫ₐ b.hom) ≫ₐ b.inv = _
    rw [Mor.seq_assoc,Mor.seq_assoc,b.hom_inv,Mor.seq_aid]
  · exact p.le_of q (fun _ =>
      ((route ha.symm hb (fun _ => (a.inv_hom_seq _).symm)).right _).attain)

lemma feedback (close : ClosePorts w) {f g}
    (hf : Allowed w.k.good (A ⊗ₚ Z) (B ⊗ₚ Z) F 0 f)
    (hg : ∀ i, Runs A B (g i))
    (h : ∀ i, Feedback Z.obj (f i) (g i)) :
    (market w).val A B F 0 g ≤ (market w).val (A ⊗ₚ Z) (B ⊗ₚ Z) F 0 f :=
  (lists.canonical ⟨hf.source.left,hf.target.left,hf.scores,hg⟩).le_of
    (lists.canonical hf) (fun _ => ((close A B Z hf.source.right h).right _).attain)

/-! ## Tensor product -/

omit lists in
private lemma duo_attain {P P' : Player w (words w.t L)} {Q Q' : Player w (words w.t K)}
    {R R' : Player w (words w.t (L × K))}
    (r : R.Duplicate ((P.par Q).pull (unzip _)))
    (r' : R' = (P'.par Q').pull (unzip _)) (z : ℝ) :
    (R * R').Attain z ↔ ((P * P').par (Q * Q')).Attain z := by
  subst R'
  refine (Iff.trans ⟨(r.1.right _).attain,(r.2.right _).attain⟩ ?_)
  rw [← pull_mul]
  let e (i) : words w.t (L × K) i ≃ (words w.t L ×ₗ words w.t K) i :=
    ⟨unzip _ i,fun p j => (p.1 j,p.2 j),fun _ => rfl,fun _ => rfl⟩
  refine (attain_equiv _ (K := words w.t (L × K)) e).trans ?_
  unfold par
  rw [pull_mul,pull_mul]
  exact ⟨(Sim.shuffle ..).attain,(Sim.shuffle ..).attain⟩

omit lists [Finite L] [Finite K] in
lemma allowed_tensor {f g}
    (hf : Allowed w.k.good A B F 0 f) (hg : Allowed w.k.good A' B' G 0 g) :
    Allowed w.k.good (A ⊗ₚ A') (B ⊗ₚ B') (F.prod G) 0 (fun i => f i.1 ⊗ₐ g i.2) :=
  ⟨hf.source.pair hg.source,hf.target.pair hg.target,.const _,
    fun _ => (hf.runs _).tensor (hg.runs _)⟩

lemma tensor [TableLaw w] (deals : Contracts w) {f g}
    (hf : Allowed w.k.good A B F 0 f) (hg : Allowed w.k.good A' B' G 0 g) :
    (market w).val (A ⊗ₚ A') (B ⊗ₚ B') (F.prod G) 0 (fun i => f i.1 ⊗ₐ g i.2) =
      (market w).val A B F 0 f + (market w).val A' B' G 0 g := by
  apply (lists (allowed_tensor hf hg)
    ((Desk.fits_canonical ..).duo (Desk.fits_canonical ..))).unique
  apply ((lists.canonical hf).par (lists.canonical hg)).of_iff
  apply duo_attain (deals.tensor ..)
  unfold par Desk.duo
  rw [pull_mul,pull_pull,pull_pull,Desk.play_pull,Desk.play_pull,Desk.play_pair]

/-! ## Translation -/

omit lists in
private lemma later_job {u : A.pos → ℝ} {v : B.pos → ℝ}
    (f : L → Mor A.obj B.obj) (t : ℝ)
    (hu : ∀ i, u i = A.time i + t) (hv : ∀ i, v i = B.time i + t) :
    (job w A B f).Later (job w (A.retime u) (B.retime v) f) t := by
  have a : u = (A.mapTime (· + t)).time :=
    funext fun i => (hu i).trans (A.mapTime_time (· + t) i).symm
  have b : v = (B.mapTime (· + t)).time :=
    funext fun i => (hv i).trans (B.mapTime_time (· + t) i).symm
  rw [a,b]
  rintro _ _ ⟨x,y,h,g,rfl⟩
  refine ⟨_,_,h.later t,g.later t,
    congrArg (fun s => { parcel w.t A B f x y with bill := s }) ?_⟩
  change x.bill + y.bill + t*(x.rate+y.rate) = _
  rw [mul_add]
  exact add_add_add_comm ..

omit lists in
private lemma earlier_desk (D : Desk (H × ℝ) (words w.t L)) (t : ℝ) :
    ((D.place (later t)).play w).Later (D.play w) (-t) := by
  have e : (D.place (later t)).place (later (-t)) = D := by
    refine congrArg (fun z : D.pos → H × ℝ => {D with site := z}) (funext fun j => ?_)
    exact Prod.ext rfl (add_neg_cancel_right ..)
  have h := (D.place (later t)).later_play (w := w) (-t)
  rwa [e] at h

lemma translate [TableLaw w] {f} (h : Allowed w.k.good A B F 0 f) (t : ℝ) :
    (market w).val (A.mapTime (· + t)) (B.mapTime (· + t))
      (F.map (fun x => (x.1,x.2+t))) 0 f =
    (market w).val A B F 0 f := by
  let A' := A.mapTime (· + t)
  let B' := B.mapTime (· + t)
  have h' : Allowed w.k.good A' B' (F.map (later t)) 0 f :=
    ⟨h.source,h.target,.const _,fun i =>
      (h.runs i).mapTime fun _ _ le => add_le_add_left le _⟩
  have a := lists.canonical h
  have b := lists h' ((Desk.fits_canonical ..).place (later t))
  apply le_antisymm
  · have r : (job w A' B' f).Later (job w A B f) (-t) :=
      later_job (A := A') (B := B') (u := A.time) (v := B.time) f _
        (fun i => by unfold A'; rw [Ports.mapTime_time,add_neg_cancel_right])
        (fun i => by unfold B'; rw [Ports.mapTime_time,add_neg_cancel_right])
    exact b.le_of a fun _ => (r.mul (earlier_desk _ t)).attain
  · have r : (job w A B f).Later (job w A' B' f) t :=
      later_job f t (A.mapTime_time (· + t)) (B.mapTime_time (· + t))
    exact a.le_of b fun _ => (r.mul (Desk.later_play ..)).attain

/-! ## Diagonal, unit -/

lemma diag [TableLaw w] (deals : Contracts w) [Nonempty L]
    (W : Finset (H × ℝ)) (h : W.Nonempty) :
    (market w).val .one .one (Format.diag W h) 0 (fun _ : L => aid _) =
      ↑((market w).width W * Real.log (Nat.card L)) := by
  have a : Allowed w.k.good .one .one (Format.diag W h) 0 (fun _ : L => aid _) :=
    ⟨.one,.one,.const _,fun _ => .id _⟩
  have full : Full w.t (words w.t L) (Real.log (Nat.card L)) :=
    ⟨(small_words w.t L).nonneg,card_words w.t L⟩
  apply (lists a (Desk.fits_echo ..)).unique
  apply (Desk.echo_price w W full).of_iff
  intro z
  exact ⟨(((deals.unit L).1.right _).trans ((Sim.comm ..).trans (Sim.unit _))).attain,
    (((Sim.pad _).trans (Sim.comm ..)).trans ((deals.unit L).2.right _)).attain⟩

lemma unit [TableLaw w] (deals : Contracts w) : (market w).scalar (aid _) = 0 := by
  let W : Finset (H × ℝ) := {(0,0)}
  unfold Price.scalar Price.cost
  have h : W.Nonempty := Finset.singleton_nonempty _
  rw [Subsingleton.elim Format.triv (Format.diag W h),lists.diag deals]
  simp

/-! ## Free same-color bound -/

lemma free (freeCap : FreeCap w)
    (f : L → Mor A.obj B.obj)
    (a : A.Good w.k.good) (b : B.Good w.k.good)
    {s c} (ha : A.At s c) (hb : B.At s c)
    (hf : ∀ l, w.k.Free (f l)) :
    (market w).val A B (Format.single (0,s)) 0 f ≤ 0 :=
  (lists.single ⟨a,b,.const _,fun _ => .instant ha hb _⟩).cap_iff.mp
    (freeCap A B a b ha hb hf)

lemma rat_le (freeCap : FreeCap w) (q : ℚ) :
    (market w).scalar (q • aid _) ≤ 0 := by
  unfold Price.scalar Price.cost
  rw [Subsingleton.elim Format.triv (Format.single (0,(0:ℝ)))]
  exact lists.free freeCap (c := 0) _ .one .one .one .one
    fun _ => (w.k.free_id _).qsmul _

end ListedMarket

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

/-!
# Raw pricing and cheap scalars
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Tensor (Format)
open scoped Ac

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H] {w : World I C H}

private theorem seq [TableLaw w] (lists : ListedMarket w) (deals : Contracts w)
    (route : Routes w) (close : ClosePorts w)
    {A B D : Ports C} {L K : Type} [Finite L] [Finite K]
    {F : Format (H × ℝ) L} {G : Format (H × ℝ) K} {f g}
    (hf : Allowed w.k.good A B F 0 f) (hg : Allowed w.k.good B D G 0 g) :
    (market w).val A D (F.prod G) 0 (fun i => f i.1 ≫ₐ g i.2) ≤
      (market w).val A B F 0 f + (market w).val B D G 0 g := by
  have h := ListedMarket.allowed_tensor hf hg
  have b := Rewire.braid B D
  rw [← lists.tensor deals hf hg, ← lists.rewire route h (.refl _) b]
  refine lists.feedback close (h.rewire (.refl _) b)
    (fun i => (hf.runs _).seq (hg.runs _)) (fun i => ?_)
  rw [IsoA.refl_hom,Mor.aid_seq]
  exact Feedback.seq ..

theorem market_raw [TableLaw w] (lists : ListedMarket w) (deals : Contracts w)
    (route : Routes w) (close : ClosePorts w) (free : FreeCap w) (d : Discard w) :
    (market w).Raw w.k.good where
  good_unit := w.k.good_unit
  good_tensor := Kit.good.tensor
  unit := lists.unit deals
  zero := d.zero
  tensor := lists.tensor deals
  seq := seq lists deals route close
  rewire := lists.rewire route
  feedback := lists.feedback close
  erase := d.erase
  structural f a b ha hb s :=
    lists.free free _ a b ha hb fun i => (loose_of_structural w.k (s i)).1
  width_nonneg := Desk.width_nonneg w
  width_empty := Desk.width_empty w
  width_singleton := Desk.width_singleton w
  diag := lists.diag deals
  translate := lists.translate
  dominance W _ _ _ := by
    obtain ⟨c,cn,k⟩ := d.dominance W
    refine ⟨c,cn,?_⟩
    intro _ _ _ _ _ _ _ _ f g h a b e _ _
    exact k f g h a b e

theorem market_cheap (lists : ListedMarket w) (free : FreeCap w)
    (raw : (market w).Raw w.k.good) (score : (market w).ScoreLaw w.k.good)
    (q : ℚ) (hq : q ≠ 0) :
    (market w).score.scalar (q • aid _) = 0 := by
  let I₁ := aid (tUnit C)
  let F : Format (H × ℝ) Unit := .triv
  have allowed (s : ℚ) : Allowed w.k.good .one .one F 0 (fun _ => s • I₁) :=
    .trivial _ .one .one (.forward fun i => nomatch i)
  have u : (q • I₁) ≫ₐ (q⁻¹ • I₁) = I₁ := by
    rw [Mor.qsmul_seq,Mor.seq_qsmul,smul_smul,mul_inv_cancel₀ hq,one_smul]
    exact Mor.aid_seq _
  have g : (market w).val .one .one (F.prod F) 0 (fun _ => I₁) = 0 := by
    let W : Finset (H × ℝ) := {(0,0)}
    rw [Subsingleton.elim (F.prod F) (Format.diag W (Finset.singleton_nonempty _)), raw.diag]
    simp
  have le := raw.seq (allowed q) (allowed q⁻¹)
  rw [u,g] at le
  refine (score.unscored (allowed q)).trans
    (le_antisymm (lists.rat_le free q) (le.trans ?_))
  exact add_le_of_nonpos_right (lists.rat_le free _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
