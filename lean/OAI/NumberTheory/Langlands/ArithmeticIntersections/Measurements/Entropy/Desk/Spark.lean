module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Till
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.Record
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.MarketPrices
import OAI.NumberTheory.Langlands.Tensor.WidthBasic

/-!
# Starting record

A full-entropy record for padding. Independent expansion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter Multiset
open scoped Topology
open Thin

set_option autoImplicit false

open Real (log)

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L] [Nonempty L]

def sparkCode (L : Type) : Code L := info id

omit [Nonempty L] in
lemma rate_of_const (a : Pad V L) (c : ℝ) (h : ∀ p i, (a.pack p i).price = c) :
    a.rate = c := by
  obtain ⟨i⟩ := (V.B.mean two).nonempty
  have k : V.B.price a.pack = c := le_antisymm
    (V.B.price_le fun p j => (h p j).le) ((h two i).ge.trans (V.B.le_price ..))
  rw [Pad.rate,k,EReal.toReal_coe]

lemma sample_spark (v : Book V.N) (p i) :
    ((record (V := V) v (sparkCode L)).pack p i).price = 0 := by
  rw [sparkCode,record_info]
  exact (V.B.loc p i).D.price_record_id v

lemma rate_spark (v : Book V.N) : (record (V := V) v (sparkCode L)).rate = 0 :=
  rate_of_const _ _ (fun p i => by rw [sample_spark,EReal.coe_zero])


lemma rate_pair_spark (a : Apt V.N) (x y) :
    (record (V := V) (a.site x) (sparkCode L) ⊔ record (a.site y) (sparkCode L)).rate =
      dist x y * log (Nat.card L) := by
  classical
  apply rate_of_const
  intro p i
  rw [← Tensor.meanWidth_pair,← (V.B.loc p i).bookLaw.width_apt a,sparkCode,
      record_info, record_info, ← Scene.price_records_id _ _ (by simp)]
  simp
  rfl

/-- Standby at a station. -/
def wick (b : Post) : Stack V L :=
  fun σ _ => b.send (sparkCode L) σ 0

lemma wick_sound (b : Post) : Sound (wick (V := V) (L := L) b) :=
  ⟨b.stable _,fun _ _ _ => ⟨b.ok ..,fun p i => (sample_spark _ p i).ge⟩⟩

lemma wick_badge (b : Post) : Badge (wick (V := V) (L := L) b) 0 0 0 := by
  refine ⟨wick_sound b,?_,?_,?_⟩
  · intro _ _
    simp only [wick,sub_self,mul_zero]
    exact Reaches.const
  · exact .of_forall fun E ε he => .of_forall fun _ => (b.compare ..).cost (by linarith)
  · refine .of_forall fun E ε he => .of_forall fun σ => ?_
    exact le_trans (b := 0) (by linarith)
      (Finset.sum_nonneg fun _ _ => ((wick_sound b).base σ).loss_nonneg _)

omit [Nonempty L] in
lemma wick_pin (b : Post) : Pin (wick (V := V) b) b (sparkCode L) := fun _ _ => le_rfl


lemma wick_energy (b : Post) :
    energy (wick (V := V) b) b (sparkCode L) = log (Nat.card L) := by
  have eq (σ) : increment (wick (V := V) b) b (sparkCode L) σ 1 = log (Nat.card L) := by
    simp only [increment,query,wick,Post.send,axis_eq,rate_pair_spark,rate_spark]
    rw [dist_comm,dist_eq_norm,← sub_smul,norm_smul]
    simp [Post.time]
  exact tendsto_nhds_unique ((wick_pin b).tends_one (wick_sound b))
    (by simp_rw [eq]; exact tendsto_const_nhds)

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

abbrev bareBundle (V : Venue) (L : Type) [Finite L] [Nonempty L] : Bundle V where
  file := {
    A := Frame.seq 0
    L := L
    q := {Rod.post 0 (sparkCode L)}
    cap := 0
  }
  port := Rod.post 0 (sparkCode L)
  mem := by simp
  axial := rfl

lemma spark (T : Teller V) {m : ℕ} (b : Post) (ok : TailClock m b.clock) :
    ∃ (x : Load T) (p : Past x m) (r : Root p L) (A : Stack V L),
      (∀ i, (x.u i).file.A.C → False) ∧ Made r A 0 ∧
      Ready A {⟨b,sparkCode L,log (Nat.card L)⟩} ∧ r.Allows b.clock (sparkCode L) := by
  have w : Standby (wick (V := V) b) 0 b (sparkCode L) :=
    ⟨_,(wick_sound b).live,wick_pin b⟩
  obtain ⟨n,h,f,hn⟩ := (w.promote.and ((w.ready.sound.fresh b).and (eventually_ge_atTop m))).exists
  let d := b.clock - (b.next n).clock

  let A := liftBy d (reveal (wick (V := V) b) b (sparkCode L) n)
  have bd : Badge A 0 0 0 := by
    apply Badge.lift
    have k := ((postage_copy b _).afford (wick_pin b) f (wick_sound b)).badge (wick_badge b)
    simpa [reveal,append] using k
  have gen : Generated T.P (bareBundle V L).file :=
    .ordinary _ (Frame.total_seq _) (fun _ _ k => k _ (bareBundle V L).mem)
      (by simp [bareBundle,Quiver.cost,Rod.cost,Rod.post,Rod.bare])
  let x := Load.one T _ gen
  let p : Past x m :=
    ⟨fun _ _ _ => 0,fun _ _ i => Fin.elim0 i,fun _ _ i => Fin.elim0 i⟩
  let r := Root.one p (ok.add (ok.sub (ok.next hn)))
  have eq : r.code = sparkCode L := Root.one_code _ _
  refine ⟨x,p,r,A,fun _ i => Fin.elim0 i,
    ⟨_,_,_,_,Ink.post ok eq.ge,?_,?_,bd.cost
      (le_add_of_nonneg_right x.discount_nonneg)⟩,?_,ok,eq.ge⟩
  · have rear : mix ((bareBundle V L).page ∘ p.wire ()) =
        fun _ => axis (sparkCode L) 0 := by
      funext σ a i
      simp [mix,Bundle.page,File.pad,bareBundle]
    rw [Root.one_scene,rear]
    funext σ
    simp [plate,A,Raster.vert,reveal_eq,liftBy,wick,Post.send,vert_axis]
    rw [show b.time σ (σ n) + d.read σ = b.clock.read σ from
      add_sub_cancel ..]
  · rw [Load.cap,Fintype.sum_unique]
    exact add_zero (0:ℝ) |>.le
  · have e : (b.next n).lift d = b := by
      rw [Post.lift,show (b.next n).clock + d = b.clock by unfold d; abel]; rfl
    simpa [launched,wick_energy,Cast.lift,Actor.lift,e] using h.lift d

def expanded (x : Code L) (M : Type) : Code (L × M) :=
  x.pull Prod.fst ⊔ info Prod.snd

lemma Till.expand [SaveAPI] {T : Teller V} {A : Stack V L} {b : Post} {x : Code L} {c}
    (p : Till T A b x c) (M : Type) [Finite M] [Nonempty M] :
    ∃ B : Stack V (L × M), Till T B b (expanded x M) c ∧
      Extension A B Prod.fst ∧
      energy B b (expanded x M) = energy A b x + log (Nat.card M) ∧
      ∀ y : Code L, energy B b (y.pull Prod.fst) = energy A b y := by

  have s := p.sound
  obtain ⟨_,_,_,_,U,_,k,w,u,g⟩ := p
  rw [singleton_add] at u w
  obtain ⟨_,_,_,B,e,l,h,v⟩ := spark (L := M) T b u.head.1
  let t : Actor L := ⟨b,x,energy A b x⟩
  let t' : Actor M := ⟨b,sparkCode M,log (Nat.card M)⟩
  have r : Purse T (stacksBoth A B) (t.pull Prod.fst ::ₘ {t'.pull Prod.snd}) c := by
    have f := w.both h
    have a := u.fst.add ((Usable.empty.cons (a := t') v).snd)
    refine ⟨_,_,_,_,_,_,k.both l e,?_,?_,by rw [add_zero]; exact g.along extension_fst⟩ <;>
      rw [cons_add,add_comm ({_} : Cast _)]
    · simpa [Cast.both,Cast.pull] using f
    · simpa [Cast.pull] using a
  have q := r.merge (R := 0)
  exact ⟨_,q.till,extension_fst,q.singleton_energy,fun _ => energy_left s h.sound⟩



end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
