module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Run
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit.Placed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit.StabilizeBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StabilizeConstruction.StabilizeClosure
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.ULExist
import OAI.NumberTheory.Langlands.RankUL.ULComplete
import OAI.NumberTheory.Langlands.RankUL.ULArr

/-!
# Rank indiscernibility for Ramsey runs

Embed stabilized target space into the UL of the source stabilization;
this transfers all formulas on slots.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup
open scoped Topology

namespace Station

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [LinearOrder ι]
  {K : WordKit}

variable {L : WordKit}

private theorem embed {I : Type} {U : UFrame I} [U.CI]
    (W : WordUL U K L) (S : K.Stabilization) (T : L.Stabilization)
    {V : RankPP Mat} (Q : RankPP.UL U (fun _ => S.space.toRankPP) V) :
    ∃ g : T.space.Emb V, ∀ {X : Word} (e : X.Placement) {a} (p : I → (K.sys X).pred a),
      g (T.put e ((W.atWord X).cls p)) = Q.cls (fun i => S.put e (p i)) := by
  let F : L.Placed T.space.toRankPP := ⟨T.putEmb, T.put_cyl⟩
  have hd : F.IsDense := F.isDense_iff.mpr T.dense
  let r {X : Word} (e : X.Placement) :=
    (W.atWord X).mapEmb Q (fun _ => S.putEmb e)
  have hr {X : Word} (e : X.Placement) {a} (p : I → (K.sys X).pred a) :
      r e ((W.atWord X).cls p) = Q.cls (fun i => S.put e (p i)) :=
    (W.atWord X).mapEmb_cls Q (fun _ => S.putEmb e) p
  let G : L.Placed V :=
    ⟨r, by
      intro X Y f e a x
      obtain ⟨p,rfl⟩ := (W.atWord X).surj x
      rw [← W.cyl, hr, hr]
      exact Q.cls_congr (.of_forall fun _ => S.put_cyl ..)⟩
  have := Q.complete
  obtain ⟨g,hg⟩ := hd.exists_extend G
  exact ⟨g, fun e _ p => (hg e _).trans (hr e p)⟩

variable {A : Station G ℤ K} {B : Station G ι L} {P : Plan ι}

theorem Run.term (R : A.Run P B) (S : K.Stabilization) (T : L.Stabilization)
    {κ : Type} (e : κ → ι) {a} (t : PPTerm (SlotVar G κ) a) :
    Tendsto (fun k => S.space.len
      (t.eval (slotEval S.space.toRawPP (A.placed S) (P.pos k ∘ e)))) P.u.f
      (𝓝 (T.space.len (t.eval (slotEval T.space.toRawPP (B.placed T) e)))) := by
  have b : RankPP.Bdd P.u (fun _ => S.space.toRankPP) :=
    fun _ => ⟨_, .of_forall fun _ => le_rfl⟩
  obtain ⟨V, ⟨Q⟩⟩ := b.exists_ul
  obtain ⟨g,hg⟩ := embed R.toWordUL S T Q
  have commute :
      g (t.eval (slotEval T.space.toRawPP (B.placed T) e)) = Q.cls (fun k =>
      t.eval (slotEval S.space.toRawPP (A.placed S) (P.pos k ∘ e))) := by
    induction t with
    | var x =>
      cases x
      simp only [PPTerm.eval, slotEval, placed]
      erw [← R.slot, hg]
      simp [Finsupp.mapDomain_fun_comp]
    | top | bot => simp
    | sup _ _ ih jh | inf _ _ ih jh => simp [ih,jh]
    | map _ _ ih | pre _ _ ih => simp [ih]
  rw [← g.len_app, commute]
  exact Q.tendsto_len _

theorem Run.indisc (R : A.Run P B) (hp : P.Ramsey) (T : L.Stabilization) : B.Indisc T := by
  let S := K.stabilize
  intro κ _ _ e e' he he' a t
  let f (d : κ → ℤ) := S.space.len (t.eval (slotEval S.space.toRawPP (A.placed S) d))
  have h (d : κ → ι) :
      Tendsto f (P.u.f.map (fun k => P.pos k ∘ d))
        (𝓝 (T.space.len (t.eval (slotEval T.space.toRawPP (B.placed T) d)))) :=
    tendsto_map'_iff.mpr (R.term S T d t)
  refine tendsto_nhds_unique (h e) ?_
  rw [hp e e' he he']
  exact h e'

end Station
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
