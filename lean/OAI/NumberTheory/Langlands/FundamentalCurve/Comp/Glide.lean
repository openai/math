module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveComponent.Have
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.FrameSource.ComponentFrameSource
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.FrameSuffices
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.PointCriterion
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.RayScore
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Pulse.Pop
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.GalCompatible
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProjBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Dense
import OAI.NumberTheory.Langlands.Base.Good
public import OAI.NumberTheory.Langlands.BaseAmbient

/-! From the frame and point theorems to the component theorem. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

open ArithmeticIntersections Filter GalCompact _root_.Topology

variable {B : Base} (T : Tower B) [T.Valid]

/-- Joint horizon hits for two finite projections: the given level
and an Artin level. -/
private theorem joint (q : LieQuotient T.K) [Finite q.G]
    (L : GField) (k : T.K) {s : Set Nat.Primes} (S : s ∈ cofinite) :
    ∃ p ∈ s, ∃ e, (T.motion q).h p e = q.proj k ∧
      (B.artin L).h p e = artin T.K L k := by
  obtain ⟨r,⟨u,U,e⟩,v,V,f⟩ :=
    ((T.proj_motion q).factor_eventually.and (T.proj_artin L).factor_eventually).exists
  let z : TimeGroup r.G := (1,r.proj k)
  have A : (u z).2 = q.proj k := congrArg Prod.snd (DFunLike.congr_fun e (1,k))
  have C : (v z).2 = artin T.K L k := congrArg Prod.snd (DFunLike.congr_fun f (1,k))
  have h : ∀ᶠ x in 𝓝 z, (u x).2 = q.proj k ∧ (v x).2 = artin T.K L k :=
    ((map_continuous u).snd.continuousAt.eventually ((isOpen_discrete {q.proj k}).eventually_mem A)).and
      ((map_continuous v).snd.continuousAt.eventually
        ((isOpen_discrete {artin T.K L k}).eventually_mem C))
  obtain ⟨t,p,⟨⟨a,b⟩,ps⟩,-,g,d⟩ :=
    ((T.isLevel r).hit ((U.event.and V.event).and (cosparse_le_cofinite S)) h).exists
  let x : TimeGroup r.G := (Multiplicative.ofAdd t,1)
  have e' : (u x).2 = 1 := by
    simpa [x] using congrArg Prod.snd (DFunLike.congr_fun e (x.1,1))
  have f' : (v x).2 = 1 := by
    simpa [x] using congrArg Prod.snd (DFunLike.congr_fun f (x.1,1))
  refine ⟨p,ps,g,?_⟩
  dsimp [x] at e' f'
  simp only [Set.mem_ofPred_eq,map_div,Prod.snd_div,e',f',div_one,a,b] at d
  exact d

theorem levelPoint [Base.HaveDual] [FrameSource] [FrameSuffices] [Arith.HaveGroupingKit] :
    LevelPoint := by
  intro B _ T _ q _
  obtain ⟨E,_,_,d⟩ := B.exists_dual
  let := Fintype.ofFinite q.G
  obtain ⟨p,s,h⟩ := FrameSource.frames d.symm T q
  obtain ⟨r,m⟩ := (p.often (Nat.cast_pos.mpr Nat.card_pos)).exists
  obtain ⟨⟨sea,f⟩,t⟩ := h r m
  obtain ⟨⟨v,a⟩,w⟩ := t sea f
  obtain ⟨δ,l,k⟩ := SectorRay.scores q.G
  obtain ⟨_,_,u,b,-,e⟩ := w v a δ l k
  obtain ⟨_,_,sz,rk,c⟩ := FrameSuffices.point b (e.symm ▸ p.remove r)
  refine ⟨_,_,_,sz,rk,?_⟩
  rw [e] at c
  filter_upwards [s,c,eventually_cofinite_ne r]
  rintro p s c n ⟨e,z⟩
  exact c ⟨s e z,n⟩

theorem glide [Arith.HaveGroupingKit] (h : LevelPoint) :
    HaveComponent := by
  constructor
  intro B _ T _
  apply componentArtin_of_hasPoint
  intro N n
  let q : LieQuotient T.K := ⟨N.toSubgroup, inferInstance, IsLie.isCompactLie _⟩
  have card : N.toSubgroup.index = Nat.card q.G := by
    change q.kernel.index = _
    rw [← q.ker_proj, Subgroup.index_ker, MonoidHom.range_eq_top.mpr q.proj_surjective]
    simp
  rw [card] at n
  have := (Nat.card_pos_iff.mp (zero_lt_one.trans n)).2
  obtain ⟨_, L,x,-,b,c⟩ := h T q
  refine ⟨_,card.le.trans b,?_⟩
  refine dense_univ.mono fun k _ z => ?_
  obtain ⟨p,d,i,j,F⟩ := joint T q L k c
  rw [artin_apply, B.artin_h] at F
  have mt := d ⟨i,j.trans ((q.proj_eq_one k).mpr z)⟩ ⟨_, B.p_sector ..⟩ _ F.symm
  unfold Majority
  have pos : 0 < (Nat.card (conjugates (L.emb x)) : ℝ) := by exact_mod_cast
    ((zero_lt_one.trans n).trans_le b)
  rw [← Nat.cast_lt (α := ℝ),Nat.cast_mul, Nat.cast_ofNat]
  linarith

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
