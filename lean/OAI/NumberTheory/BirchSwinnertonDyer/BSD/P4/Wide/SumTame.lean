module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.SumMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.MapTame

/-! Tameness and finite sums (possibly varying number of summands). -/

@[expose] public section
noncomputable section

universe v u₀

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound

namespace BSD.P4.Wide
open TameSys

variable {V I : Type} {C : Type u₀} [Category.{v} C] [Preadditive C]
variable {T : TameSys C} {P : Pack C} [T.Law] [T.Packs P]
variable {h : V → ℝ} {u : I → ℝ} {J : I → Type} [∀ i, Finite (J i)]

variable (hc : Moderate u fun i => Nat.card (J i))

namespace Band

variable {X Y : ∀ i, J i → Band C} {F : ∀ i j, (X i j).Frame}

include hc

theorem Test.sum (hx : Test T (fun p : Sigma J => u p.1) (fun p => X p.1 p.2)) :
    Test T u (fun i => sum P (X i)) where
  B mk ml := Packs.sum hc (hx.B (mk.comp _) (ml.comp _))
  tr mk ml mk' ml' hk hl := Packs.diag hc
    (hx.B (mk.comp _) (ml.comp _)) (hx.B (mk'.comp _) (ml'.comp _))
    (hx.tr (mk.comp _) (ml.comp _) (mk'.comp _) (ml'.comp _) (fun _ => hk _) (fun _ => hl _))


theorem Frame.Test.sum (hf : Frame.Test T (fun p : Sigma J => u p.1) (fun p => F p.1 p.2)) :
    Frame.Test T u (fun i => Frame.sum P (F i)) where
  obj := hf.obj.sum hc
  split mk ml mm hk hl :=
    have k := mk.comp (Sigma.fst (β:=J))
    have l := ml.comp (Sigma.fst (β:=J))
    have m := mm.comp (Sigma.fst (β:=J))
    have s := hf.split k l m (fun _ => hk _) (fun _ => hl _)
    ⟨Packs.diag hc (hf.obj.B k m) (hf.obj.B l m) s.r,
     Packs.diag hc (hf.obj.B k l) (hf.obj.B k m) s.s⟩

theorem Tame.sum (hx : Tame T (fun p : Sigma J => u p.1) (fun p => X p.1 p.2)) :
    Tame T u (fun i => sum P (X i)) :=
  fun _ _ r e => Test.sum ((hc.comp r).mono e)
    (hx (fun p : Σ i, J (r i) => ⟨r p.1,p.2⟩) (e.comp Sigma.fst))

theorem Frame.Tame.sum (hf : Frame.Tame T (fun p : Sigma J => u p.1) (fun p => F p.1 p.2)) :
    Frame.Tame T u (fun i => Frame.sum P (F i)) :=
  fun _ _ r e => Frame.Test.sum ((hc.comp r).mono e)
    (hf (fun p : Σ i, J (r i) => ⟨r p.1,p.2⟩) (e.comp Sigma.fst))


theorem MapTame.ι (hf : Frame.Tame T (fun p : Sigma J => u p.1) (fun p => F p.1 p.2)) :
    MapTame T (fun p : Sigma J => u p.1) (fun p => sum.ι P (X p.1) p.2) := by
  intro K w r e
  let r' (p : Σ i, J (r i).1) : Sigma J := ⟨(r p.1).1,p.2⟩
  have hc' := (hc.comp (fun i => (r i).1)).mono e
  have hf' := (hf.reindex r').mono (e.comp Sigma.fst)
  refine MapTest.of_strict ((hf.reindex r).mono e) (hf'.sum (F:=fun i => F (r i).1) hc')
    (fun _ => sum.ι_fits _ _ _) fun {k l} mk ml => ?_
  simp only [sum.ι_app]
  exact (Packs.ι (X:=fun i j => (X (r i).1 j).B (k i) (l i)) hc'
    (hf'.obj.here.B (mk.comp _) (ml.comp _))).reindex (fun i => ⟨i,(r i).2⟩)

theorem MapTame.π (hf : Frame.Tame T (fun p : Sigma J => u p.1) (fun p => F p.1 p.2)) :
    MapTame T (fun p : Sigma J => u p.1) (fun p => sum.π P (X p.1) p.2) := by
  intro K w r e
  let r' (p : Σ i, J (r i).1) : Sigma J := ⟨(r p.1).1,p.2⟩
  have hc' := (hc.comp (fun i => (r i).1)).mono e
  have hf' := (hf.reindex r').mono (e.comp Sigma.fst)
  refine MapTest.of_strict (hf'.sum (F:=fun i => F (r i).1) hc') ((hf.reindex r).mono e)
    (fun _ => sum.π_fits _ _ _) fun {k l} mk ml => ?_
  simp only [sum.π_app]
  exact (Packs.π (X:=fun i j => (X (r i).1 j).B (k i) (l i)) hc'
    (hf'.obj.here.B (mk.comp _) (ml.comp _))).reindex (fun i => ⟨i,(r i).2⟩)
variable {A : I → Band C}

theorem MapTest.desc {f : ∀ i j, X i j ⟶ A i}
    (hX : Test T (fun p : Sigma J => u p.1) (fun p => X p.1 p.2))
    (hf : MapTest T (fun p : Sigma J => u p.1) (fun p => f p.1 p.2)) :
    MapTest T u (fun i => sum.desc P (f i)) where
  app mk ml mk' ml' hk hl := by
    simp only [sum.desc_app]
    exact Packs.desc hc (hX.B (mk.comp _) (ml.comp _))
      (hf.app (mk.comp _) (ml.comp _) (mk'.comp _) (ml'.comp _)
        (fun p => (sum.desc_allows ..).mp (hk p.1) p.2) (fun p => (sum.desc_allows ..).mp (hl p.1) p.2))

theorem MapTame.desc {f : ∀ i j, X i j ⟶ A i}
    (hX : Tame T (fun p : Sigma J => u p.1) (fun p => X p.1 p.2))
    (hf : MapTame T (fun p : Sigma J => u p.1) (fun p => f p.1 p.2)) :
    MapTame T u (fun i => sum.desc P (f i)) :=
  fun _ _ r e =>
    let r' (p : Σ i, J (r i)) : Sigma J := ⟨r p.1,p.2⟩
    MapTest.desc ((hc.comp r).mono e) (hX r' (e.comp Sigma.fst))
      (hf r' (e.comp Sigma.fst))

theorem MapTest.lift {f : ∀ i j, A i ⟶ X i j}
    (hX : Test T (fun p : Sigma J => u p.1) (fun p => X p.1 p.2))
    (hf : MapTest T (fun p : Sigma J => u p.1) (fun p => f p.1 p.2)) :
    MapTest T u (fun i => sum.lift P (f i)) where
  app mk ml mk' ml' hk hl := by
    simp only [sum.lift_app]
    exact Packs.lift hc (hX.B (mk'.comp _) (ml'.comp _))
      (hf.app (mk.comp _) (ml.comp _) (mk'.comp _) (ml'.comp _)
        (fun p => (sum.lift_allows ..).mp (hk p.1) p.2) (fun p => (sum.lift_allows ..).mp (hl p.1) p.2))

theorem MapTame.lift {f : ∀ i j, A i ⟶ X i j}
    (hX : Tame T (fun p : Sigma J => u p.1) (fun p => X p.1 p.2))
    (hf : MapTame T (fun p : Sigma J => u p.1) (fun p => f p.1 p.2)) :
    MapTame T u (fun i => sum.lift P (f i)) :=
  fun _ _ r e =>
    let r' (p : Σ i, J (r i)) : Sigma J := ⟨r p.1,p.2⟩
    MapTest.lift ((hc.comp r).mono e) (hX r' (e.comp Sigma.fst))
      (hf r' (e.comp Sigma.fst))

theorem MapTest.diag {f : ∀ i j, X i j ⟶ Y i j}
    (hX : Test T (fun p : Sigma J => u p.1) (fun p => X p.1 p.2))
    (hY : Test T (fun p : Sigma J => u p.1) (fun p => Y p.1 p.2))
    (hf : MapTest T (fun p : Sigma J => u p.1) (fun p => f p.1 p.2)) :
    MapTest T u (fun i => sum.diag P (f i)) where
  app mk ml mk' ml' hk hl := by
    simp only [sum.diag_app]
    exact Packs.diag hc (hX.B (mk.comp _) (ml.comp _)) (hY.B (mk'.comp _) (ml'.comp _))
      (hf.app (mk.comp _) (ml.comp _) (mk'.comp _) (ml'.comp _)
        (fun p => (sum.diag_allows ..).mp (hk p.1) p.2) (fun p => (sum.diag_allows ..).mp (hl p.1) p.2))

theorem MapTame.diag {f : ∀ i j, X i j ⟶ Y i j}
    (hX : Tame T (fun p : Sigma J => u p.1) (fun p => X p.1 p.2))
    (hY : Tame T (fun p : Sigma J => u p.1) (fun p => Y p.1 p.2))
    (hf : MapTame T (fun p : Sigma J => u p.1) (fun p => f p.1 p.2)) :
    MapTame T u (fun i => sum.diag P (f i)) :=
  fun _ _ r e =>
    let r' (p : Σ i, J (r i)) : Sigma J := ⟨r p.1,p.2⟩
    MapTest.diag ((hc.comp r).mono e) (hX r' (e.comp Sigma.fst)) (hY r' (e.comp Sigma.fst))
      (hf r' (e.comp Sigma.fst))


end Band

theorem moderate_ciSup {f : ∀ i, J i → ℝ}
    (h : Moderate (fun p : Sigma J => u p.1) (fun p => f p.1 p.2)) :
    Moderate u (fun i => iSup (f i)) := by
  obtain ⟨g,hg⟩ := h
  refine ⟨g, fun i => ?_⟩
  cases isEmpty_or_nonempty (J i)
  · simp [g.nonneg]
  obtain ⟨j,e⟩ := exists_eq_ciSup_of_finite (f:=f i)
  simpa only [e] using hg ⟨i,j⟩

theorem moderate_ciInf {f : ∀ i, J i → ℝ}
    (h : Moderate (fun p : Sigma J => u p.1) (fun p => f p.1 p.2)) :
    Moderate u (fun i => iInf (f i)) := by
  obtain ⟨g,hg⟩ := h
  refine ⟨g, fun i => ?_⟩
  cases isEmpty_or_nonempty (J i)
  · simp [g.nonneg]
  obtain ⟨j,e⟩ := exists_eq_ciInf_of_finite (f:=f i)
  simpa only [e] using hg ⟨i,j⟩

variable {X Y : ∀ i, J i → Wide V C} {F : ∀ i j, (X i j).Frame}

include hc

theorem Test.sum (hx : Test T h (fun p : Sigma J => u p.1) (fun p => X p.1 p.2)) :
    Test T h u (fun i => sum P (X i)) where
  ceil := moderate_ciSup hx.ceil
  floor := moderate_ciInf hx.floor
  E ma ha := Packs.sum hc (hx.E (ma.comp _) (fun p => (ha p.1).part p.2))
  band mv := Band.Test.sum hc (hx.band (mv.comp _))
  inc ma mb ha ab := Packs.diag hc
    (hx.E (ma.comp _) (fun p => (ha p.1).part p.2))
    (hx.E (mb.comp _) (fun p => ((ha p.1).mono (ab p.1)).part p.2))
    (hx.inc (ma.comp _) (mb.comp _) (fun p => (ha p.1).part p.2) (fun _ => ab _))
  read mv ma mk ml ha hk := Packs.diag hc
    (hx.E (ma.comp _) (fun p => (ha p.1).part p.2))
    ((hx.band (mv.comp _)).B (mk.comp _) (ml.comp _))
    (hx.read (mv.comp _) (ma.comp _) (mk.comp _) (ml.comp _)
      (fun p => (ha p.1).part p.2) (fun _ => hk _))


theorem Frame.Test.sum (hf : Frame.Test T h (fun p : Sigma J => u p.1) (fun p => F p.1 p.2)) :
    Frame.Test T h u (fun i => Frame.sum P (F i)) where
  obj := hf.obj.sum hc
  band mv := Band.Frame.Test.sum hc (hf.band (mv.comp _))
  bump {v} _ _ mv ma mb ha ab :=
    have ga := hf.obj.E (ma.comp _) (fun p => (ha p.1).part p.2)
    have gb := hf.obj.E (mb.comp _) (fun p => ((ha p.1).mono (ab p.1).le).part p.2)
    have g := (hf.obj.band (mv.comp _)).B ((mb.eval v).neg.comp _) ((ma.eval v).neg.comp _)
    have s := hf.bump (mv.comp _) (ma.comp _) (mb.comp _)
      (fun p => (ha p.1).part p.2) (fun _ => ab _)
    ⟨Packs.diag hc gb ga s.r, Packs.diag hc g gb s.s⟩
  detect {v} _ _ mv ma mb ha hb ab := Packs.diag hc
    ((hf.obj.band (mv.comp _)).B ((mb.eval v).neg.comp _) ((ma.eval v).neg.comp _))
    (hf.obj.E (mb.comp _) (fun p => (hb p.1).part p.2))
    (hf.detect (mv.comp _) (ma.comp _) (mb.comp _)
      (fun p => (ha p.1).part p.2) (fun p => (hb p.1).part p.2) (fun _ => ab _))

theorem Tame.sum (hx : Tame T h (fun p : Sigma J => u p.1) (fun p => X p.1 p.2)) :
    Tame T h u (fun i => sum P (X i)) :=
  fun _ _ r e => Test.sum ((hc.comp r).mono e)
    (hx (fun p : Σ i, J (r i) => ⟨r p.1,p.2⟩) (e.comp Sigma.fst))

theorem Frame.Tame.sum (hf : Frame.Tame T h (fun p : Sigma J => u p.1) (fun p => F p.1 p.2)) :
    Frame.Tame T h u (fun i => Frame.sum P (F i)) :=
  fun _ _ r e => Frame.Test.sum ((hc.comp r).mono e)
    (hf (fun p : Σ i, J (r i) => ⟨r p.1,p.2⟩) (e.comp Sigma.fst))

section
variable [Nonempty V] {A : I → Wide V C}

theorem MapTest.desc {f : ∀ i j, X i j ⟶ A i}
    (hX : Test T h (fun p : Sigma J => u p.1) (fun p => X p.1 p.2))
    (hf : MapTest T h (fun p : Sigma J => u p.1) (fun p => f p.1 p.2)) :
    MapTest T h u (fun i => sum.desc P (f i)) where
  localMap mv := by
    simp only [sum.desc_localMap]
    exact Band.MapTest.desc hc (hX.band (mv.comp _))
      (hf.localMap (mv.comp _))
  onE ma mb ha hb hab := by
    simp only [sum.desc_onE]
    exact Packs.desc hc (hX.E (ma.comp _) (fun p => (ha p.1).part p.2))
      (hf.onE (ma.comp _) (mb.comp _) (fun p => (ha p.1).part p.2)
        (fun p => hb p.1) (fun p => (sum.desc_allows ..).mp (hab p.1) p.2))

theorem MapTame.desc {f : ∀ i j, X i j ⟶ A i}
    (hX : Tame T h (fun p : Sigma J => u p.1) (fun p => X p.1 p.2))
    (hf : MapTame T h (fun p : Sigma J => u p.1) (fun p => f p.1 p.2)) :
    MapTame T h u (fun i => sum.desc P (f i)) :=
  fun _ _ r e =>
    let r' (p : Σ i, J (r i)) : Sigma J := ⟨r p.1,p.2⟩
    MapTest.desc ((hc.comp r).mono e) (hX r' (e.comp Sigma.fst))
      (hf r' (e.comp Sigma.fst))

theorem MapTest.lift {f : ∀ i j, A i ⟶ X i j}
    (hX : Test T h (fun p : Sigma J => u p.1) (fun p => X p.1 p.2))
    (hf : MapTest T h (fun p : Sigma J => u p.1) (fun p => f p.1 p.2)) :
    MapTest T h u (fun i => sum.lift P (f i)) where
  localMap mv := by
    simp only [sum.lift_localMap]
    exact Band.MapTest.lift hc (hX.band (mv.comp _))
      (hf.localMap (mv.comp _))
  onE ma mb ha hb hab := by
    simp only [sum.lift_onE]
    exact Packs.lift hc (hX.E (mb.comp _) (fun p => (hb p.1).part p.2))
      (hf.onE (ma.comp _) (mb.comp _) (fun p => ha p.1)
        (fun p => (hb p.1).part p.2) (fun p => (sum.lift_allows ..).mp (hab p.1) p.2))

theorem MapTame.lift {f : ∀ i j, A i ⟶ X i j}
    (hX : Tame T h (fun p : Sigma J => u p.1) (fun p => X p.1 p.2))
    (hf : MapTame T h (fun p : Sigma J => u p.1) (fun p => f p.1 p.2)) :
    MapTame T h u (fun i => sum.lift P (f i)) :=
  fun _ _ r e =>
    let r' (p : Σ i, J (r i)) : Sigma J := ⟨r p.1,p.2⟩
    MapTest.lift ((hc.comp r).mono e) (hX r' (e.comp Sigma.fst))
      (hf r' (e.comp Sigma.fst))

theorem MapTest.diag {f : ∀ i j, X i j ⟶ Y i j}
    (hX : Test T h (fun p : Sigma J => u p.1) (fun p => X p.1 p.2))
    (hY : Test T h (fun p : Sigma J => u p.1) (fun p => Y p.1 p.2))
    (hf : MapTest T h (fun p : Sigma J => u p.1) (fun p => f p.1 p.2)) :
    MapTest T h u (fun i => sum.diag P (f i)) where
  localMap mv := by
    simp only [sum.diag_localMap]
    exact Band.MapTest.diag hc (hX.band (mv.comp _)) (hY.band (mv.comp _))
      (hf.localMap (mv.comp _))
  onE ma mb ha hb hab := by
    simp only [sum.diag_onE]
    exact Packs.diag hc (hX.E (ma.comp _) (fun p => (ha p.1).part p.2))
      (hY.E (mb.comp _) (fun p => (hb p.1).part p.2))
      (hf.onE (ma.comp _) (mb.comp _) (fun p => (ha p.1).part p.2)
        (fun p => (hb p.1).part p.2) (fun p => (sum.diag_allows ..).mp (hab p.1) p.2))

theorem MapTame.diag {f : ∀ i j, X i j ⟶ Y i j}
    (hX : Tame T h (fun p : Sigma J => u p.1) (fun p => X p.1 p.2))
    (hY : Tame T h (fun p : Sigma J => u p.1) (fun p => Y p.1 p.2))
    (hf : MapTame T h (fun p : Sigma J => u p.1) (fun p => f p.1 p.2)) :
    MapTame T h u (fun i => sum.diag P (f i)) :=
  fun _ _ r e =>
    let r' (p : Σ i, J (r i)) : Sigma J := ⟨r p.1,p.2⟩
    MapTest.diag ((hc.comp r).mono e) (hX r' (e.comp Sigma.fst)) (hY r' (e.comp Sigma.fst))
      (hf r' (e.comp Sigma.fst))

end

variable [Nontrivial V]

theorem MapTame.ι (hf : Frame.Tame T h (fun p : Sigma J => u p.1) (fun p => F p.1 p.2)) :
    MapTame T h (fun p : Sigma J => u p.1) (fun p => sum.ι P (X p.1) p.2) :=
  let v := Classical.arbitrary V
  have mv := Moderate.const (fun p : Sigma J => u p.1) (h v)
  MapTame.of_one hf ((hf.sum hc).reindex Sigma.fst) (Fee.Tame.one ..)
    (fun _ => sum.ι_fits _ _ _) mv
    (Band.MapTame.ι (P:=P) (F:=fun i j => (F i j).band v) hc (hf.band mv))

theorem MapTame.π (hf : Frame.Tame T h (fun p : Sigma J => u p.1) (fun p => F p.1 p.2)) :
    MapTame T h (fun p : Sigma J => u p.1) (fun p => sum.π P (X p.1) p.2) :=
  let v := Classical.arbitrary V
  have mv := Moderate.const (fun p : Sigma J => u p.1) (h v)
  MapTame.of_one ((hf.sum hc).reindex Sigma.fst) hf (Fee.Tame.one ..)
    (fun _ => sum.π_fits _ _ _) mv
    (Band.MapTame.π (P:=P) (F:=fun i j => (F i j).band v) hc (hf.band mv))

end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
