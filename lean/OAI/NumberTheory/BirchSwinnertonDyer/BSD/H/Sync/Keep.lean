module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync.Marks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Ornament.Persist

/-!
# Persistence of matrix markings

Supports finite sets of measured places increasing through ultralimits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync

open H2 _root_.Filter Filter CategoryTheory MonoidalCategory
open BSD.P2 (Level)
open Mat

variable {R : Rig} {F : Level}

open Raw

/-- Matrix ornament on a height system. -/
abbrev Marked (vs : Set (FPlace F)) (X : HSystem (places F) R) : Prop :=
  Markable vs X.toSystem X.h

namespace Marked

section

variable {vs : Set (FPlace F)} {X : HSystem (places F) R}

lemma embed {R' : Rig} {Y : HSystem (places F) R'} {c : ℝ}
    (f : X.Embedding Y c) (h : Marked vs X) : Marked vs Y := by
  refine Markable.map f.toEmbedding ?_ h
  intro A x r hr
  calc
    Y.h (f.gen.map x) ≤ _ := f.h_le x
    _ ≤ (c^2).toNNReal • (r : WithTop ℝ) := by gcongr
    _ = _ := by rw [Cost.nn_smul_coe (sq_nonneg c)]

lemma dense (h : Marked vs X) : Marked vs X.dense := by
  refine Markable.reflect X.denseEmb.gen X.denseEmb.loc (fun _ => X.denseEmb.map_R _)
    (fun _ => le_rfl) ?_ h
  exact fun y hy => ⟨⟨y,X.mem_denseRegion y hy.ne⟩,rfl⟩

end

variable {I : Type} [Nonempty I] {G : I → Rig}

section

variable (s : ∀ i, Spine (G i))

@[instance_reducible] def weave : Spine (piRig G) where
  A r := piObj _ 1 (fun i => (s i).bare r)
  B r := piObj _ 2 (fun i => (s i).cnt_b r)
  C r := piObj _ 3 (fun i => (s i).cnt_c r)
  bare _ := cnt_piObj ..
  double r := piFrame (fun i => (s i).double r)
  triple r := piFrame (fun i => (s i).triple r)
  unit := piIso (fun i => (s i).unit)

lemma rows_weave (i r p q) :
    (piEval G i).map ((weave s).rows r p q) = (s i).rows r p q := by rfl

lemma cylinder_weave (i r) :
    (piEval G i).mapIso ((weave s).cylinder r) = (s i).cylinder r := by rfl

end

variable {l : Ultrafilter I} {b : ℝ}

section

variable {X : ∀ i, Raw (G i)}
  {P : (piAmbient l X).Region} {A B C : piRig G} {s : SumFrame A B C}

lemma carry {f : A ⟶ B} {x : P.raw.pt A} {y : P.raw.pt B} {a d}
    (hx : Sits x a) (hy : Sits y d)
    (h : ∀ᶠ i in l.toFilter, Carry (a i) ((piEval G i).map f) (d i)) :
    Carry x f y := by
  intro T t
  exact ((hx.blk hy t).act _).eq (hx.blk hy t) (h.mono fun i hi => by
    rw [t.map_shearIso]; apply hi)

lemma over {x : P.raw.pt C} {a} (hx : Sits x a)
    (h : ∀ᶠ i in l.toFilter, Over (s.image (piEval G i)) b (a i)) :
    Over s b x where
  inter := (hx.inf ((sits_zero.shift b).blk sits_zero s)).eq sits_zero (h.mono fun _ => Over.inter)
  union := (hx.sup ((sits_zero.shift b).blk sits_zero s)).eq (sits_zero.shift b)
    (h.mono fun _ => Over.union)
  moment := tendsto_nhds_unique_of_eventuallyEq ((sits_zero.dist_lim hx).pow 2)
    (tendsto_const_nhds.mul hx.vol_lim) (h.mono fun _ => Over.moment)

lemma sits_over {a : ∀ i, (X i).pt (C i)} (hb : 0 ≤ b)
    (h : ∀ᶠ i in l.toFilter, Over (s.image (piEval G i)) b (a i)) :
    Sits (pack (piAmbient l X).tightRegion a) a := by
  have bd : CAT.UL.Bd l 0 a := ⟨b, h.mono fun i hi => by
    simpa [dist_comm] using dist_le_shift hb hi.nonneg hi.le⟩
  have hx := seat_piMk (X := X) (A := C) bd
  exact sits_pack bd <| (Near.refl 0).of_between ((Near.refl 0).shift_right b)
    (seat_zero.le hx (h.mono fun _ => Over.nonneg))
    (hx.le (seat_zero.shift b) (h.mono fun _ => Over.le))

end

variable {vs : I → Set (FPlace F)} {ws : Set (FPlace F)}
  {X : ∀ i, HSystem (places F) (G i)}

lemma ul (l : Ultrafilter I) (h : ∀ i, Marked (vs i) (X i))
    (hw : ∀ v ∈ ws, ∀ᶠ i in l.toFilter, v ∈ vs i) :
    Marked ws (HSystem.ul l X) := by
  intro b hb
  let m := fun i => (h i hb).some
  let s := weave (fun i => (m i).toSpine)
  let a := Speed.limit l (fun i => (m i).speed)
  let U := HSystem.ul l X
  let g {r} (M : Family F r) : U.gen.pt (s.B r) := pack _ fun i => (m i).graph M
  let p {r} (M N : Family F r) : U.gen.pt (s.C r) := pack _ fun i => (m i).pair M N
  have og {r} {M : Family F r} (hM : Eligible a M) :
      ∀ᶠ i in l.toFilter, Over ((s.double r).image (piEval G i)) b ((m i).graph M) :=
    hM.eventually_of_limit.mono fun i => (m i).over_graph
  have op {r} {M N : Family F r} (hM : Eligible a M) (hN : Eligible a N) :
      ∀ᶠ i in l.toFilter, Over ((s.triple r).image (piEval G i)) b ((m i).pair M N) := by
    filter_upwards [hM.eventually_of_limit, hN.eventually_of_limit] with i
    exact (m i).over_pair
  have sg {r} {M : Family F r} (hM : Eligible a M) :
      Sits (g M) (fun i => (m i).graph M) := sits_over hb.le (og hM)
  have sp {r} {M N : Family F r} (hM : Eligible a M) (hN : Eligible a N) :
      Sits (p M N) (fun i => (m i).pair M N) := sits_over hb.le (op hM hN)
  refine ⟨{
    toSpine := s
    speed := a
    graph := g
    pair := p
    over_graph hM := over (sg hM) (og hM)
    over_pair hM hN := over (sp hM hN) (op hM hN)
    carry := ?_
    scalar := ?_
    calibration := ?_
    price_graph := ?_
    price_pair := ?_
  }⟩
  · intro r M N L u v hM hN hL ent
    apply carry (sp hM hN) (sg hL)
    change ∀ᶠ i in l.toFilter, Entails (m i).speed M N u v L at ent
    filter_upwards [hM.eventually_of_limit, hN.eventually_of_limit,
      hL.eventually_of_limit, ent] with i hM hN hL he
    exact (m i).carry hM hN hL he
  · intro r d hd
    refine (sg (hd.times r)).eq ((sits_zero.ten (sg hd)).act _) ?_
    exact hd.eventually_of_limit.mono fun i => (m i).scalar r
  · intro v hv d t w hd D hp ht
    refine (((sg hd).scale t).R v).eq (sits_zero.blk (sits_zero.shift _) _) ?_
    filter_upwards [hd.eventually_of_limit, Deep.limit_iff.mp D, hw v hv] with i hd D v
    exact (m i).calibration v hd D hp ht
  · intro r M d w hM hw lead
    refine (sg hM).h_le ?_
    filter_upwards [hM.eventually_of_limit, Lead.limit_iff.mp lead] with i hM lead
    exact (m i).price_graph hM hw lead
  · intro r M N d w hM hN hw lead lead'
    refine (sp hM hN).h_le ?_
    filter_upwards [hM.eventually_of_limit, hN.eventually_of_limit,
      Lead.limit_iff.mp lead, Lead.limit_iff.mp lead'] with i hM hN lead lead'
    exact (m i).price_pair hM hN hw lead lead'

end Marked

/-- Matrix markings together with any theory. -/
def border (T : Set Law) (vs : Set (FPlace F)) : Ornament (places F) where
  mark := Marked vs
  embed := Marked.embed
  persists := Ornament.persists_iff.mpr {
    dense := Marked.dense
    ul := fun l h => Marked.ul l h (fun _ hv => .of_forall fun _ => hv)
  }
  theory := T

lemma border_ul {I : Type} [Nonempty I] {G : I → Rig}
    {T : Set Law} {vs : I → Set (FPlace F)} {ws : Set (FPlace F)}
    {X : ∀ i, HSystem (places F) (G i)} (l : Ultrafilter I)
    (h : ∀ i, (border T (vs i)).On (X i))
    (hw : ∀ v ∈ ws, ∀ᶠ i in l.toFilter, v ∈ vs i) :
    (border T ws).On (HSystem.ul l X) :=
  ⟨Marked.ul l (fun i => (h i).1) hw,
    fun L hL => HSystem.obeys_ul (.of_forall fun i => (h i).2 L hL)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync
