module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct.Read

/-!
# Scored readings: elementary rules
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct

open OC Filter

namespace Env
open scoped Ac Classical
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed (Ports)
variable {s : Scale} {F : Type} [CommRing F]
variable {R : Ac.{0}} [Tensor R] {g : R → Prop}
variable {N L : Type} {T U : Tag N}
variable {A B A' B' C : Bundle s}
variable (e : Env s F N R g)
variable [Finite L]
variable {f : Entries F L A B T}
variable {p : Ink N A} {q : Ink N B}

lemma read_congr (h : Valid e.p A B T f) {z}
    (k : ∀ l t, ∀ᶠ n in s.U, ∀ y x, f l t n y x = z l t n y x) :
    e.reader.read A B T f = e.reader.read A B T z := by
  unfold reader; dsimp only
  refine iSup_congr fun p => iSup_congr fun a => iSup_congr fun _ =>
    iSup_congr fun q => iSup_congr fun b => iSup_congr fun _ => ?_
  refine e.congr (e.valid h a b) fun l t => (k l t.2.1).mono fun n kn y x => ?_
  rw [spot, spot, kn]

lemma read_zero (T) (t : A.grade = B.grade) :
    e.reader.read A B T (fun (_ : L) _ _ _ _ => 0) = ⊥ := by
  refine le_bot_iff.mp (e.read_le fun p _ _ q _ _ => ?_)
  unfold swatch
  unfold spot
  simp only [ite_self]
  exact (e.zero _ t).le

variable {M : Type} [Finite M]

lemma read_pull (u : M → L) (h : Valid e.p A B T f) :
    e.reader.read A B T (fun m => f (u m)) = Probe.pull u (e.reader.read A B T f) := by
  simp only [reader, Probe.pull_iSup]
  exact iSup_congr fun p => iSup_congr fun a => iSup_congr fun _ =>
    iSup_congr fun q => iSup_congr fun b => iSup_congr fun _ =>
      e.pull (e.valid h a b) u


lemma read_push (u : L → M) (h : Valid e.p A B T f) :
    e.reader.read A B T (fun m t n y x => ∑ᶠ l, if u l = m then f l t n y x else 0) =
    Probe.push u (e.reader.read A B T f) := by
  simp only [reader, Probe.push_iSup]
  refine iSup_congr fun p => iSup_congr fun a => iSup_congr fun _ =>
    iSup_congr fun q => iSup_congr fun b => iSup_congr fun _ => ?_
  unfold swatch
  refine Eq.trans (congrArg _ ?_) (e.push (e.valid h a b) u)
  funext m t n y x
  by_cases k : p.ink n x = t.1 ∧ q.ink n y = t.2.2 <;>
    simp [spot, k]

lemma read_slots (X Y : Slots s) {f : Entries F L (ofSlots X) (ofSlots Y) T}
    (h : Valid e.p (ofSlots X) (ofSlots Y) T f) :
    e.reader.read (ofSlots X) (ofSlots Y) T f =
      e.q.token (e.port X) (e.port Y) T.fmt T.score (fun l t => e.send X Y (f l t)) :=
  (e.plain h (by simp) (by simp)).trans (e.mounted (.self X) (.self Y) h)

lemma send_unit :
    e.send .one .one (fun _ _ _ => 1) = aid _ := by
  refine Eq.trans (congrArg (e.send _ _) ?_) (e.compat.incarnation.id _)
  funext n y x
  rw [OC.Mat.id, OC.Mat.ofFn_apply, ite_eq_left (show x = y from rfl)]

lemma read_one :
    e.reader.read .one .one .one (fun (_ : L) _ _ _ _ => 1) = 1 := by
  refine Eq.trans (e.read_slots .one .one
    (.forward rfl (fun i => nomatch i) (fun _ _ => .one rfl))) ?_
  exact Eq.trans (congrArg (e.q.token _ _ _ _) (funext fun _ => funext fun _ =>
    e.send_unit)) e.q.token_one


lemma read_tag (T : Tag N) (u : L → T.Val) :
    e.reader.read .one .one T (fun l i _ _ _ => if u l = i then 1 else 0) =
    e.q.tag T.fmt T.score u := by
  refine Eq.trans (e.read_slots .one .one (.forward rfl (fun i => nomatch i)
    (fun _ _ => .of_bool rfl (by intros; split <;> simp)))) ?_
  unfold Scene.tag
  refine congrArg (e.q.token _ _ _ _) ?_
  funext l i
  rw [spot_def]
  by_cases h : u l = i
  · simp only [ite_eq_left h]
    exact e.send_unit
  · simp only [ite_eq_right h]
    exact e.link_zero (.self .one) (.self .one) rfl

variable {z : Entries F L A' B' U}
variable {r : Ink N A'} {t : Ink N B'}

lemma swatch_tensor (h : Valid e.p A B T f) (k : Valid e.p A' B' U z)
    (a : p.Permit e) (b : q.Permit e) (c : r.Permit e) (d : t.Permit e) :
    e.swatch (p.pair r) (q.pair t) (T ⊗ₜₛ U)
      (fun l i n y x => f l i.1 n y.1 x.1 * z l i.2 n y.2 x.2) =
    e.swatch p q T f * e.swatch r t U z := by
  have v := e.valid h a b
  have w := e.valid k c d
  unfold swatch
  rw [← e.tensor v w]
  let σ : (dye p q T ⊗ₜₛ dye r t U).Val ≃ (dye (p.pair r) (q.pair t) (T ⊗ₜₛ U)).Val :=
    ⟨fun i => ((i.1.1,i.2.1),(i.1.2.1,i.2.2.1),(i.1.2.2,i.2.2.2)),
     fun i => ((i.1.1,i.2.1.1,i.2.2.1),(i.1.2,i.2.1.2,i.2.2.2)),
     fun _ => rfl, fun _ => rfl⟩
  refine e.reindex (v.tensor w) σ (fun _ _ _ => ?_) (fun _ => ?_) ?_
  · simp only [dye, Ink.pair, Tensor.Format.prod, σ, Equiv.coe_fn_mk]
    tauto
  · simp only [dye, Ink.pair, σ, Equiv.coe_fn_mk]
    ring
  · intros
    simp [spot,Ink.pair,σ]
    split_ifs <;> first | rfl | exfalso; tauto

lemma approx_eq {D : ProbeData.{1}} {x y : Probe D L}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y.shift ε ∧ y ≤ x.shift ε) :
    x = y :=
  le_antisymm (Probe.le_of_le_shift fun _ k => (h _ k).1) (Probe.le_of_le_shift fun _ k => (h _ k).2)

lemma read_tensor (h : Valid e.p A B T f) (k : Valid e.p A' B' U z) :
    e.reader.read (A ⊗ᵦ A') (B ⊗ᵦ B') (T ⊗ₜₛ U)
      (fun l i n y x => f l i.1 n y.1 x.1 * z l i.2 n y.2 x.2) =
    e.reader.read A B T f * e.reader.read A' B' U z := by
  refine approx_eq fun ε he => ?_
  have hp : 0 < ε/4 := by positivity
  obtain ⟨_,a⟩ := Ink.exists_fine e A hp
  obtain ⟨_,b⟩ := Ink.exists_fine e B hp
  obtain ⟨_,c⟩ := Ink.exists_fine e A' hp
  obtain ⟨_,d⟩ := Ink.exists_fine e B' hp
  rw [show ε = ε/4+ε/4+(ε/4+ε/4) by ring]
  have eq := e.swatch_tensor h k a.toPermit b.toPermit c.toPermit d.toPermit
  refine ⟨(e.upper (h.tensor k) (a.pair c) (b.pair d)).trans (Probe.shift_mono
    (eq.trans_le (mul_le_mul' (e.lower a b) (e.lower c d))) le_rfl), ?_⟩
  rw [EReal.coe_add]
  exact (Probe.le_shift_mul (e.upper h a b) (e.upper k c d)).trans
    (Probe.shift_mono (eq.symm.trans_le (e.lower (a.pair c) (b.pair d))) le_rfl)


lemma read_instant {I : Type} [Finite I] (o : Book N) (v : I → ℝ)
    (f : I → Block F A B) (a : ∀ i, (0,A.time i) = o) (b : ∀ i, (0,B.time i) = o)
    (t : A.grade = B.grade) (k : ∀ i, Allowed e.p A B (f i)) (c : ℝ)
    (w : ∀ d > c, ∀ i, ∀ᶠ n in s.U, ∀ y x,
      e.p.le n (f i n y x) (d - (A.score n x + B.score n y + v i))) :
    e.reader.price A B (.single o v) f ≤ c := by
  have h : Valid e.p A B (.single o v) (fun _ : Unit => f) :=
    .forward t (fun i j => le_of_eq (congrArg Prod.snd ((a i).trans (b j).symm))) (fun _ => k)
  have u : A.On {o} := fun i => Finset.mem_singleton.mpr (a i)
  have z : B.On {o} := fun i => Finset.mem_singleton.mpr (b i)
  simp only [Reader.price, reader, Probe.price_iSup, iSup_le_iff]
  refine fun p g pg q k qg => e.instant u z ?_ (e.valid h g k) c ?_
  · intro x hx i j
    exact ⟨g.on _ u hx _ _, (Tags.single_eqAt ..).mpr
      (fun r => False.elim (hx (Finset.mem_singleton.mpr r))), k.on _ z hx _ _⟩
  · rintro d hd ⟨i,t,j⟩
    filter_upwards [pg,qg,w d hd t] with n pa qb f y x
    rw [spot]
    split
    · next g =>
      obtain ⟨rfl,rfl⟩ := g
      change e.p.le n _ (d - (p.fee n x + (v t + q.fee n y)))
      rw [add_comm (v t), ← add_assoc]
      exact e.p.le_mono (f y x) (sub_le_sub le_rfl
        (add_le_add_left (add_le_add (pa x) (qb y)) _))
    · exact e.p.le_zero ..

end Env
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct
