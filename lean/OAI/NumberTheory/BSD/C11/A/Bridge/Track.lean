module

public import OAI.NumberTheory.BSD.C11.A.Bridge.Basic
public import OAI.NumberTheory.BSD.C11.A.Bridge.LimitAPI
public import OAI.NumberTheory.ShaFiniteness.Flags.Levels
import OAI.NumberTheory.BSD.C09.Relax.Upper
import OAI.NumberTheory.BSD.C05.Flags.Push
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsLaw
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsPush

/-!
# Lifting finite flags in rank limits

Representatives supported on common discrete levels.
-/

@[expose] public section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter Topology

namespace OAI.NumberTheory.BSD.C11.Bridge

variable {ι κ : Type} {U : Ultrafilter ι}
variable {L M : ι → Type*} {K N : Type*}
variable [∀ i, RankLat (L i)] [∀ i, RankLat (M i)] [RankLat K] [RankLat N]

structure Track (r : RLim U 1 L K) (g : Levels) (A : ∀ i, F (L i)) (a : F K) : Prop where
  support : g.Supports a
  each (i) : g.Supports (A i)
  lim (j : Fin g.n) : r.lim (fun i => cut (A i) (g j.succ)) = cut a (g j.succ)

namespace Track

variable {r : RLim U 1 L K} {p : RLim U 1 M N}
variable {g k : Levels} {A T : ∀ i, F (L i)} {a t : F K}
variable (h : Track r g A a)
include h

lemma push {f : ∀ i, L i → M i} {e : K → N}
    (hf : ∀ i, Embed 1 (f i)) (he : Embed 1 e)
    (hp : ∀ x, p.lim (fun i => f i (x i)) = e (r.lim x)) :
    Track p g (fun i => pushF (f i) (A i)) (pushF e a) where
  support := h.support.push he.toPush
  each i := (h.each i).push (hf i).toPush
  lim j := by
    simp only [(hf _).toPush.cut_pushF, he.toPush.cut_pushF]
    rw [hp, h.lim]

lemma tendsto_len : Tendsto (fun i => len (A i)) U (𝓝 (len a)) := by
  simp only [h.support.len_eq, (h.each _).len_eq, rate_F]
  refine (tendsto_const_nhds.mul ?_).add (tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul ?_)
  · simpa [show r.lim ⊤ = ⊤ from r.lim_top] using r.tendsto_len ⊤
  · simpa [h.lim] using r.tendsto_len (fun i => cut (A i) (g j.succ))

lemma tendsto_pair_ind (x : ∀ i, L i) :
    Tendsto (fun i => pair (A i) (indic (x i))) U (𝓝 (pair a (indic (r.lim x)))) := by
  simp only [indic, h.support.pair_ind_eq, (h.each _).pair_ind_eq]
  refine (tendsto_const_nhds.mul ?_).add (tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul ?_)
  · simpa using r.tendsto_len x
  · simpa [r.lim_inf, h.lim] using r.tendsto_len (fun i => cut (A i) (g j.succ) ⊓ x i)

lemma tendsto_pair (h' : Track r k T t) :
    Tendsto (fun i => pair (A i) (T i)) U (𝓝 (pair a t)) := by
  simp only [h.support.pair_eq, (h.each _).pair_eq]
  refine (tendsto_const_nhds.mul h'.tendsto_len).add (tendsto_finsetSum _ fun j _ =>
    tendsto_const_nhds.mul ?_)
  simp_rw [pair_comm (ind _)]
  simpa only [h.lim] using h'.tendsto_pair_ind (fun i => cut (A i) (g j.succ))

lemma tendsto_size_sq : Tendsto (fun i => size (A i)^2) U (𝓝 (size a^2)) := by
  simpa only [pair_self] using h.tendsto_pair h

lemma tendsto_dist_sq (h' : Track r k T t) :
    Tendsto (fun i => dist (A i) (T i)^2) U (𝓝 (dist a t^2)) := by
  simp only [dist_sq_eq]
  exact (h.tendsto_size_sq.add h'.tendsto_size_sq).sub ((h.tendsto_pair h').const_mul _)

variable {D : ∀ i, Degree (L i)} {E : Degree K}

lemma tendsto_spread (ht : r.Rec D E ⊤)
    (hs : ∀ j : Fin g.n, r.Rec D E (fun i => cut (A i) (g j.succ))) :
    Tendsto (fun i => (D i).spread (A i)) U (𝓝 (E.spread a)) := by
  simp only [Degree.spread, h.support.spread_eq E.d_bot, (h.each _).spread_eq (D _).d_bot]
  refine (tendsto_const_nhds.mul ?_).add (tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul ?_)
  · simpa [show r.lim ⊤ = ⊤ from r.lim_top] using ht.tendsto
  · simpa [h.lim] using (hs j).tendsto

omit h

private lemma lift
    (D : ∀ i, Degree (L i)) {vis : K → Prop} (ha : On vis a)
    (P : (∀ i, L i) → Prop)
    (he : ∀ x, vis x → ∃ b, r.lim b = x ∧ (∀ i, (D i).reg (b i)) ∧ P b)
    (hs : ∀ b c, P b → P c → r.lim b ≤ r.lim c → P (b ⊓ c) ∧ P (b ⊔ c)) :
    ∃ g A, Track r g A a ∧ (∀ i, (D i).Simple (A i)) ∧
      ∀ j : Fin g.n, P (fun i => cut (A i) (g j.succ)) := by
  obtain ⟨g, hg⟩ := ha.1.levels
  have select : Paints.CanSelect (fun j : (Fin g.n)ᵒᵈ => fun b =>
      r.lim b = g.sample a (OrderDual.ofDual j) ∧
      (∀ i, (D i).reg (b i)) ∧ P b) := by
    refine ⟨fun j => he _ (ha.2 _), ?_⟩
    rintro j k b c hjk ⟨eb,rb,pb⟩ ⟨ec,rc,pc⟩
    have le : r.lim b ≤ r.lim c := by rw [eb,ec]; exact g.sample_anti a hjk
    exact ⟨⟨(r.lim_inf b c).trans ((inf_eq_left.mpr le).trans eb),
      fun i => (D i).reg_inf (rb i) (rc i), (hs b c pb pc le).1⟩,
      (r.lim_sup b c).trans ((sup_eq_right.mpr le).trans ec),
      fun i => (D i).reg_sup (rb i) (rc i), (hs b c pb pc le).2⟩
  obtain ⟨z,hz,hm⟩ := select.select
  let Z (i) (j : Fin g.n) := z (OrderDual.toDual j) i
  have hZ (i) : Antitone (Z i) := fun j k hjk => hm (a := OrderDual.toDual k)
    (b := OrderDual.toDual j) hjk i
  let A (i) : F (L i) := g.flag (Z i)
  have cut_A (i) (j) : cut (A i) (g j.succ) = Z i j := g.cut_flag (hZ i) j
  have each (i) : g.Supports (A i) := g.supports_flag _
  refine ⟨g,A,⟨hg,each,fun j => ?_⟩,fun i => ?_,fun j => ?_⟩
  · simp only [cut_A]
    exact (hz (OrderDual.toDual j)).1
  · exact ⟨(each i).simple, (each i).cases_cut (D i).reg_top (D i).reg_bot
      (fun j => by rw [cut_A]; exact (hz (OrderDual.toDual j)).2.1 i)⟩
  · simp only [cut_A]; exact (hz (OrderDual.toDual j)).2.2

lemma lift_seen (D : ∀ i, Degree (L i)) (ha : On (Seen r fun i => (D i).reg) a) :
    ∃ g A, Track r g A a ∧ ∀ i, (D i).Simple (A i) := by
  have h (x) (hx : Seen r (fun i => (D i).reg) x) :
      ∃ b, r.lim b = x ∧ (∀ i, (D i).reg (b i)) ∧ True :=
    (hx.all fun i => ⟨_,(D i).reg_top⟩).imp fun _ p => ⟨p.1,p.2,trivial⟩
  obtain ⟨g,A,t,s,-⟩ := lift D ha (fun _ => True) h fun _ _ _ _ _ => ⟨trivial,trivial⟩
  exact ⟨g,A,t,s⟩

lemma lift_relax (h : r.Relax D E) (ha : E.Simple a) :
    ∃ g A, Track r g A a ∧ (∀ i, (D i).Simple (A i)) ∧
      Tendsto (fun i => (D i).spread (A i)) U (𝓝 (E.spread a)) := by
  obtain ⟨g,A,t,s,p⟩ := lift D (on_iff.mpr ha) (r.Rec D E)
    (fun _ hx => (h.recover_all hx).imp fun _ q => ⟨q.1,q.2.2,q.2.1⟩)
    (fun _ _ hb hc hle => ⟨h.rec_inf hb hc hle, h.rec_sup hb hc hle⟩)
  exact ⟨g,A,t,s,t.tendsto_spread h.rec_top p⟩

lemma lift_q [Fintype κ]
    {d : ∀ i, QDegree κ (L i)} {e : QDegree κ K} {β : Set.Ioc (0:ℝ) 1}
    (h : QDegree.IsLimit r d e β) (v : ι → QCol κ)
    (ha : On e.reg a) :
    ∃ g A, Track r g A a ∧ (∀ i, ((d i).probe (v i)).Simple (A i)) ∧
      ∀ j : Fin g.n, QDegree.Rec r d e (fun i => cut (A i) (g j.succ)) (cut a (g j.succ)) := by
  let P b := QDegree.Rec r d e b (r.lim b)
  have hp {b x} (hb : QDegree.Rec r d e b x) : P b := by unfold P; rwa [hb.lim]
  obtain ⟨g,A,t,s,p⟩ := lift (fun i => (d i).probe (v i)) ha P
    (fun _ hx => (h.recover_all hx).imp fun _ q => ⟨q.1.lim,q.2,hp q.1⟩)
    (fun _ _ pb pc hle => (h.sort pb pc hle).imp hp hp)
  exact ⟨g,A,t,s,fun j => by rw [← t.lim]; exact p j⟩

end Track
end OAI.NumberTheory.BSD.C11.Bridge
