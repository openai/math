module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Strong
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TameSys.Preserves
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Mat.Map

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
open Filter Topology

universe v u₀


namespace BSD.Depth

/-!
# Transport of rank estimates

* `RTransport T S P`: additive functor `P` preserves tameness,
  rank nonincreasing. Induces functor `.functor r` on `RCat`.
* `REmbed`: also rank-preserving (thus faithful), full on tame families.
  Reflects completeness; functor on `RCat` fully faithful.
* `IEmbed`: also preserves and reflects integrality;
  induces fully faithful functors on `ICat`, `SCat`.

Additivity is an ordinary instance assumption throughout.
-/

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [Preadditive D] [Preadditive E] [RankCat C] [RankCat D] [RankCat E]

open RankCat

structure RTransport (T : TameSys C) (S : TameSys D) (P : C ⥤ D) : Prop
    extends T.Preserves S P where
  rk_le {X Y : C} (f : X ⟶ Y) : rk (P.map f) ≤ rk f

structure REmbed (T : TameSys C) (S : TameSys D) (P : C ⥤ D) : Prop
    extends RTransport T S P where
  rk_eq {X Y : C} (f : X ⟶ Y) : rk (P.map f) = rk f
  lift {I : Type} {u : I → ℝ} {X Y : I → C} {g : ∀ i, P.obj (X i) ⟶ P.obj (Y i)}
    (hx : T.GoodObj u X) (hy : T.GoodObj u Y) (hg : S.GoodMap u g) :
    ∃ f : ∀ i, X i ⟶ Y i, T.GoodMap u f ∧ ∀ i, P.map (f i) = g i
  rk_le f := (rk_eq f).le

structure IEmbed [IntegralCat C] [IntegralCat D]
    (T : TameSys C) (S : TameSys D) (P : C ⥤ D) : Prop extends REmbed T S P where
  intMap_iff {X Y : C} {f : X ⟶ Y} (hx : IntObj X) (hy : IntObj Y) :
    IntMap (P.map f) ↔ IntMap f

variable {T : TameSys C} {S : TameSys D} {U : TameSys E} {P : C ⥤ D} {Q : D ⥤ E}
  {I : Type} {u : I → ℝ} {l : I → Label} {r : Regime}
  {X Y : I → DSeq C} {F : ∀ i, Mat (X i) (Y i)}

namespace RTransport

variable (p : RTransport T S P)
include p

theorem comp (q : RTransport S U Q) : RTransport T U (P ⋙ Q) where
  toPreserves := p.toPreserves.comp q.toPreserves
  rk_le f := (q.rk_le _).trans (p.rk_le f)

theorem continuous [P.Additive] (X Y) :
    Continuous (P.map (X:=X) (Y:=Y)) := by
  refine (LipschitzWith.of_dist_le_mul (K:=1) (fun f g => ?_)).continuous
  rw [NNReal.coe_one, one_mul, dist_eq_rk, ← P.map_sub]
  exact p.rk_le _

theorem rtame (h : RTame T u X) : RTame S u (fun i => (X i).map P.obj) where
  format := h.format
  obj := p.obj h.obj

variable [T.Law]

theorem rwt (h : RWt T r u l F) : RWt S r u l (fun i => (F i).map P) where
  source := p.rtame h.source
  target := p.rtame h.target
  entries := p.map (h.source.entry_src r Y) (h.target.entry_tgt r X) h.entries
  charge :=
    let ⟨b,hb⟩ := h.charge
    ⟨b,fun e t ht he => hb e t ht (he.trans_le (p.rk_le _))⟩

variable [S.Law] [P.Additive] [T.RankComplete] [S.RankComplete]

@[instance_reducible]
def functor (r : Regime) : RCat T r ⥤ RCat S r where
  obj X := RCat.of _ (p.rtame X.rseq)
  map f := ⟨f.mat.map P, by obtain ⟨_,h⟩ := f.rbound; exact ⟨_, p.rwt h⟩⟩
  map_id X := MatSystem.hom_ext (Mat.map_id P)
  map_comp f g := MatSystem.hom_ext (Mat.map_comp P p.continuous
    (IsRMap.pair f.good g.good))

@[simp] theorem functor_map_mat {X Y : RCat T r} (f : X ⟶ Y) :
    ((p.functor r).map f).mat = f.mat.map P := rfl

instance : (p.functor r).Additive where
  map_add := MatSystem.hom_ext (Mat.map_add P _ _)

instance [P.Faithful] : (p.functor r).Faithful where
  map_injective h :=
    MatSystem.hom_ext (Mat.map_injective P (congrArg MatSystem.Hom.mat h))

end RTransport

namespace REmbed

variable (p : REmbed T S P)
include p

theorem comp (q : REmbed S U Q) : REmbed T U (P ⋙ Q) where
  toRTransport := p.toRTransport.comp q.toRTransport
  rk_eq f := (q.rk_eq _).trans (p.rk_eq f)
  lift hx hy hg := by
    obtain ⟨f,hf,e⟩ := q.lift (p.obj hx) (p.obj hy) hg
    obtain ⟨z,hz,e'⟩ := p.lift hx hy hf
    exact ⟨z,hz,fun i => (congrArg Q.map (e' i)).trans (e i)⟩

theorem lift_rwt [T.Law] (hx : RTame T u X) (hy : RTame T u Y)
    {G : ∀ i, Mat ((X i).map P.obj) ((Y i).map P.obj)}
    (h : RWt S r u l G) :
    ∃ F : ∀ i, Mat (X i) (Y i), RWt T r u l F ∧ ∀ i, (F i).map P = G i := by
  obtain ⟨f,hf,e⟩ := p.lift (hx.entry_src r Y) (hy.entry_tgt r X) h.entries
  let F (i) : Mat (X i) (Y i) := .of fun y x => f ⟨i,x,y⟩
  refine ⟨F,⟨hx,hy,hf,?_⟩,fun i => Mat.ext fun y x => e ⟨i,x,y⟩⟩
  obtain ⟨b,hb⟩ := h.charge
  exact ⟨b,fun z t ht hz => hb z t ht
    (hz.trans_eq ((p.rk_eq (f z)).symm.trans (congrArg rk (e z))))⟩

variable [P.Additive]

theorem isometry (X Y) : Isometry (P.map (X:=X) (Y:=Y)) :=
  Isometry.of_dist_eq fun f g => by rw [dist_eq_rk, dist_eq_rk, ← P.map_sub, p.rk_eq]

theorem faithful : P.Faithful where
  map_injective h := (p.isometry _ _).injective h

theorem rwt_iff [T.Law] (hx : RTame T u X) (hy : RTame T u Y) :
    RWt S r u l (fun i => (F i).map P) ↔ RWt T r u l F := by
  let := p.faithful
  refine ⟨fun h => ?_, p.rwt⟩
  obtain ⟨_,k,e⟩ := p.lift_rwt hx hy h
  exact k.congr fun i => Mat.map_injective P (e i)

/-- Rank completeness reflects in an embedding. -/
theorem rankComplete [T.Law] [S.RankComplete] : T.RankComplete where
  complete {I u X Y f} hx hy hf he := by
    have uplift {Z : I → C} (hz : T.GoodObj u Z) :
        T.GoodObj (fun z : I × ℕ => |u z.1| + z.2) (fun z => Z z.1) :=
      (hz.reindex Prod.fst).mono ((Poly.refl _).of_le' fun z =>
        le_add_of_nonneg_right (Nat.cast_nonneg _))
    obtain ⟨g,hg,eg⟩ := TameSys.RankComplete.complete
      (f:=fun i n => P.map (f i n)) (p.obj hx) (p.obj hy)
      (p.map (uplift hx) (uplift hy) hf)
      (fun i n => by rw [← P.map_sub, p.rk_eq]; exact he i n)
    obtain ⟨z,hz,ez⟩ := p.lift hx hy hg
    refine ⟨z,hz,fun i => (p.isometry _ _).isEmbedding.tendsto_nhds_iff.mpr ?_⟩
    rw [ez]
    exact eg i

variable [T.Law] [S.Law] [T.RankComplete] [S.RankComplete]

/-- Do not expect `Full` to synthesize automatically on
`RTransport.functor` (the transport witness is a proof; the
embedding witness might not be inferred). -/
theorem full (r : Regime) : (p.functor r).Full where
  map_surjective {X Y} g := by
    obtain ⟨_,h⟩ := g.rbound
    obtain ⟨f,hf,e⟩ := p.lift_rwt X.rseq Y.rseq h
    exact ⟨⟨f (), (hf.bound ()).isRMap⟩, MatSystem.hom_ext (e ())⟩

end REmbed

namespace IEmbed

variable [IntegralCat C] [IntegralCat D] (p : IEmbed T S P)
include p

theorem intObj {X : C} (hx : IntObj X) : IntObj (P.obj X) := by
  rw [IntObj, ← P.map_id]; exact (p.intMap_iff hx hx).mpr hx

theorem comp [IntegralCat E] (q : IEmbed S U Q) : IEmbed T U (P ⋙ Q) where
  toREmbed := p.toREmbed.comp q.toREmbed
  intMap_iff hx hy :=
    (q.intMap_iff (p.intObj hx) (p.intObj hy)).trans (p.intMap_iff hx hy)

theorem integral : REmbed T.integral S.integral P where
  rk_eq := p.rk_eq
  obj hx := ⟨p.obj hx.1, fun i => p.intObj (hx.2 i)⟩
  map hx hy hf := ⟨p.map hx.1 hy.1 hf.1, fun i =>
    (p.intMap_iff (hx.2 i) (hy.2 i)).mpr (hf.2 i)⟩
  lift hx hy hg := by
    obtain ⟨f,hf,e⟩ := p.lift hx.1 hy.1 hg.1
    refine ⟨f,⟨hf, fun i => (p.intMap_iff (hx.2 i) (hy.2 i)).mp ?_⟩,e⟩
    rw [e]; exact hg.2 i

variable [P.Additive]

theorem integral_smul_iff {X Y : DSeq C} (hx : X.Integral) (hy : Y.Integral)
    (F : Mat X Y) (d : ℕ) :
    (d • F.map P).Integral ↔ (d • F).Integral := by
  apply forall_congr' fun y => forall_congr' fun x => ?_
  rw [Mat.nsmul_apply, Mat.nsmul_apply, Mat.map_apply, ← P.map_nsmul]
  exact p.intMap_iff (hx x) (hy y)

variable [T.Law]

theorem srwt (h : SRWt T r u l F) : SRWt S r u l (fun i => (F i).map P) where
  toRWt := p.rwt h.toRWt
  source_int := (p.integral.rtame h.isource).int
  target_int := (p.integral.rtame h.itarget).int
  clear := h.clear.imp fun i _ _ hi =>
    (p.integral_smul_iff (h.source_int i) (h.target_int i) ..).mpr hi

theorem srwt_iff (hx : RTame T.integral u X) (hy : RTame T.integral u Y) :
    SRWt S r u l (fun i => (F i).map P) ↔ SRWt T r u l F :=
  ⟨fun h => ⟨(p.rwt_iff hx.of_integral hy.of_integral).mp h.toRWt,
    hx.int, hy.int, h.clear.imp fun i _ _ hi =>
      (p.integral_smul_iff (hx.int i) (hy.int i) ..).mp hi⟩, p.srwt⟩

theorem lift_srwt (hx : RTame T.integral u X) (hy : RTame T.integral u Y)
    {G : ∀ i, Mat ((X i).map P.obj) ((Y i).map P.obj)}
    (h : SRWt S r u l G) :
    ∃ F : ∀ i, Mat (X i) (Y i), SRWt T r u l F ∧ ∀ i, (F i).map P = G i := by
  obtain ⟨F,_,e⟩ := p.lift_rwt hx.of_integral hy.of_integral h.toRWt
  exact ⟨F,(p.srwt_iff hx hy).mp (h.congr fun i => (e i).symm),e⟩

variable [S.Law] [T.RankComplete] [S.RankComplete]
  [T.integral.RankComplete] [S.integral.RankComplete]

@[instance_reducible]
def strong (r : Regime) : SCat T r ⥤ SCat S r where
  obj X := SCat.of _ (p.integral.rtame X.iseq)
  map f := ⟨f.mat.map P, by obtain ⟨_,h⟩ := f.srbound; exact ⟨_, p.srwt h⟩⟩
  map_id X := MatSystem.hom_ext (Mat.map_id P)
  map_comp f g := MatSystem.hom_ext (Mat.map_comp P p.continuous
    ((IsSRMap.toR f.good).pair (IsSRMap.toR g.good)))

@[simp] theorem strong_map_mat {X Y : SCat T r} (f : X ⟶ Y) :
    ((p.strong r).map f).mat = f.mat.map P := rfl

instance : (p.strong r).Additive where
  map_add := MatSystem.hom_ext (Mat.map_add P _ _)

instance : (p.strong r).Faithful where
  map_injective h := by
    let := p.faithful
    exact MatSystem.hom_ext (Mat.map_injective P (congrArg MatSystem.Hom.mat h))

instance : (p.strong r).Full where
  map_surjective {X Y} g := by
    obtain ⟨_,h⟩ := g.srbound
    obtain ⟨f,hf,e⟩ := p.lift_srwt X.iseq Y.iseq h
    exact ⟨⟨f (), (hf.bound ()).isSRMap⟩, MatSystem.hom_ext (e ())⟩

end IEmbed
end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
