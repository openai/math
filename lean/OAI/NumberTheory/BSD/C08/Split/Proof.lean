module
public import OAI.NumberTheory.BSD.C08.Split.UltraSplitGap
public import OAI.NumberTheory.BSD.C08.Split.RepairGap
public import OAI.NumberTheory.BSD.C08.Split.SyncGap
public import OAI.NumberTheory.BSD.C06.Match.ArithAPI
public import OAI.NumberTheory.BSD.Central.UltraSplit.Rules
import OAI.NumberTheory.BSD.C08.Split.Maps
import OAI.NumberTheory.BSD.C08.Split.TowerUltra
import OAI.NumberTheory.BSD.C08.Split.Via
import OAI.NumberTheory.BSD.C06.Split.Triangle
import OAI.NumberTheory.BSD.Cat.Neutral.MapTensor
import OAI.NumberTheory.BSD.Central.Arith.ExtOps
import OAI.NumberTheory.BSD.Central.Arith.Rational
import OAI.NumberTheory.BSD.MRP.Catalyst.Ultra
import OAI.NumberTheory.BSD.Cat.Ultra.Square.Vert
import OAI.NumberTheory.BSD.Cat.Ultra.Square.Desc
import OAI.NumberTheory.BSD.Cat.Ultra.Square.Compare
import OAI.NumberTheory.BSD.Cat.Ultra.Mk

namespace OAI.NumberTheory.BSD.C08.Split
open Filter ShaFiniteness Stage Transport

variable {v : Ultrafilter ℕ}

variable {K : Type} [Group K] [MetricSpace K] [CompactSpace K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] [IsIsometricSMul K K] [IsIsometricSMul Kᵐᵒᵖ K]

section StageOnly
variable {C : Stage} [C.Full] [C.Tensor] [C.TensorFlat] [C.TensorVol]
variable {D : Stage} [D.Full] [D.Bounded] [D.Tensor] [D.TensorFlat] [D.TensorVol]
variable {E : Stage} [E.Full] [E.Bounded] [E.Tensor] [E.TensorFlat] [E.TensorVol]
variable {B : Stage} [B.Full] [B.Tensor]

variable [C.Rational] [MRP.Catalyst C] [D.Rational] [HasTower D]
variable {f : AddFun C D} [f.Exact] [f.Monoidal] [f.Vol]
variable {g : AddFun D E} [g.Exact] [g.Monoidal] [g.Vol]
variable {h : AddFun E B} [h.Exact] [h.Monoidal] [h.Vol]
variable {J : Transport (fun _ : ℕ => C) D} [J.Exact] [J.Monoidal]
variable {a : J.Accompanies f (fun _ => AddFun.id C)}

variable [_root_.OAI.NumberTheory.BSD.C08.Split.RepairGap]
  [_root_.OAI.NumberTheory.BSD.C08.Split.SyncGap]

/-- Compose diagonal, splitting and descent arrows; obtain universal splitting.
Given a square, insert ultrapowers of D and E in the middle, compare induced maps. -/
private theorem ultraSplit (hK : IsUnitary K)
    (hC : ∀ r : ℝ, 0 < r → ∃ X : C.Obj, X.vol = r)
    (hv : (v : Filter ℕ) ≤ atTop) (hJ : J.Ultra v) (ha : a.IsMonoidal)
    (hg : g.MapsSplit K) (hd : h.Descends) :
    ((h.comp g).comp f).UltraSplit K := by
  constructor
  intro I u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hP hS σ hσ
  obtain ⟨_, _, _, _, _, _, _, _, _, hQ⟩ := exists_ultra_full (fun _ => D) u
  obtain ⟨_, _, _, _, _, _, _, _, _, hR⟩ := exists_ultra_full (fun _ => E) u
  obtain ⟨F, _, _, _, p, hp⟩ :=
    Square.exists_monoidal_ultra id (fun _ => f) hP hQ (Ultrafilter.map_id _)
  obtain ⟨G, _, _, _, q, hq⟩ :=
    Square.exists_monoidal_ultra id (fun _ => g) hQ hR (Ultrafilter.map_id _)
  obtain ⟨H, _, _, _, r, hr⟩ :=
    Square.exists_monoidal_ultra id (fun _ => h) hR hS (Ultrafilter.map_id _)
  have hs := maps hK hC hv hJ ha hP hQ hp hg hq (hd.ultra hR hS.toLimit hr)
  exact hs.congr (Square.compare_mono _ _ hP.presents (hp.vert (hq.vert hr)) hσ)

end StageOnly

variable {S : ArithSys}

private theorem compose {T U : ArithSys} (f : T.Ext U) (e : S.Ext T) :
    Via (f.F.N.comp e.F.N) (f.comp e).F.N :=
  Via.symm ⟨_, f.F.monoidal_nComp e.F.toMap⟩

/-- Choose a diagonal. -/
private theorem diagonal
    {C D : Stage} [C.Tensor] [D.Tensor]
    {J : Transport (fun _ : ℕ => C) D} [J.Exact] [J.Monoidal]
    (hJ : J.Ultra v) :
    ∃ (f : AddFun C D) (_ : f.Exact) (_ : f.Monoidal) (_ : f.Vol)
      (a : J.Accompanies f (fun _ => AddFun.id C)), a.IsMonoidal :=
  ⟨_, inferInstance, inferInstance, J.diag_vol _ _ hJ.toLimit, _,
    J.diag_isMonoidal _ (hJ.diag_adm _)⟩

section
variable {C D : Stage} [C.Tensor] [D.Tensor]
variable {f : AddFun C D} [f.Monoidal]
variable {J : Transport (fun _ : ℕ => C) D} [J.Exact] [J.Monoidal]
variable {a : J.Accompanies f (fun _ => AddFun.id C)}
variable [_root_.OAI.NumberTheory.BSD.ArithSys.MatchAPI]

/-- Given an arrow C → neutral of S, and ultrapower C → D,
extend S and lift to an arrow out of D. -/
private theorem liftPower [S.A.Dense] [S.A.Trimmed] [UFree v]
    (k : AddFun C S.A.N) [k.Exact] [k.Monoidal] [k.Vol]
    (hJ : J.Ultra v) (ha : a.IsMonoidal) :
    ∃ (T : ArithSys) (_ : T.A.Dense) (_ : T.A.Trimmed) (e : S.Ext T)
      (m : AddFun D T.A.N) (_ : m.Exact) (_ : m.Monoidal) (_ : m.Vol),
      Via (m.comp f) (e.F.N.comp k) := by
  obtain ⟨T, hT, hT', e, l, _⟩ := ArithSys.MatchAPI.neutralLimit S v
  obtain ⟨m, h₁, h₂, h₃, σ, hσ⟩ :=
    Square.exists_monoidal_limit id (fun _ => k) hJ l.limit (Ultrafilter.map_id _) l.adm
  exact ⟨T, hT, hT', e, m, h₁, h₃, h₂, Via.diag ha l.mono hσ⟩

end

variable [_root_.OAI.NumberTheory.BSD.ArithSys.MatchAPI]
  [_root_.OAI.NumberTheory.BSD.UltraSplitRules] [_root_.OAI.NumberTheory.BSD.C08.Split.RepairGap]
  [_root_.OAI.NumberTheory.BSD.C08.Split.SyncGap]

private theorem assemble (S : ArithSys) [S.A.Dense] [S.A.Trimmed]
    (hv : (v : Filter ℕ) ≤ atTop) (hK : IsUnitary K) :
    ∃ (T : ArithSys) (_ : T.A.Dense) (_ : T.A.Trimmed) (e : S.Ext T),
      e.F.N.UltraSplit K := by
  -- Diagonals d : N → C and f : C → D
  have : UFree v := UFree.of_nat hv
  obtain ⟨C, _, _, _, _, _, _, _, _, hI⟩ := exists_ultra_full (fun _ => S.A.N) v
  obtain ⟨D, _, _, _, _, _, _, _, _, hJ⟩ := exists_ultra_full (fun _ => C) v
  obtain ⟨d, _, _, _, _, hd⟩ := diagonal hI
  obtain ⟨f, _, _, _, _, hf⟩ := diagonal hJ

  have := Rational.push d
  have := Rational.push f
  have hC (r : ℝ) (hr : 0 < r) : ∃ X : C.Obj, X.vol = r := by
    let s := S.A.scaler r hr
    refine ⟨d.obj (s.U.nobj s.neutral_U), ?_⟩
    rw [AddFun.vol_obj]
    exact s.rank_U
  have : MRP.Catalyst C := MRP.Catalyst.of_ultra hI (by
    obtain ⟨X, hX⟩ := hC (1/2) (by norm_num)
    exact ⟨X, by rw [hX]; norm_num⟩)
  have : HasTower D := hasTower_ultra hJ

  -- Embed D in an extension, compatibly with d then f.
  obtain ⟨S₁, _, _, e₀, k, _, _, _, hk⟩ := liftPower (S := S) (AddFun.id _) hI hd
  rw [AddFun.comp_idMonoidal] at hk
  change Via (k.comp d) e₀.F.N at hk
  obtain ⟨S₂, _, _, e₁, m, _, _, _, hm⟩ := liftPower (S := S₁) k hJ hf
  have p : Via ((m.comp f).comp d) (e₁.comp e₀).F.N :=
    (hm.pre d).trans <| (Via.assoc ..).trans <|
    (hk.post e₁.F.N).trans (compose ..)

  -- Append splitting and descent extensions.
  obtain ⟨S₃, _, _, e₂, hg⟩ := ArithSys.MatchAPI.mapsSplit S₂ K
  obtain ⟨T, hT, hT', e₃, hh⟩ := ArithSys.MatchAPI.descends S₃
  have q : Via (e₃.F.N.comp (e₂.F.N.comp m)) ((e₃.comp e₂).F.N.comp m) :=
    (Via.assoc ..).symm.trans ((compose ..).pre m)
  let e := (e₃.comp e₂).comp (e₁.comp e₀)
  have r : Via (((e₃.F.N.comp (e₂.F.N.comp m)).comp f).comp d) e.F.N :=
    ((q.pre f).pre d).trans <| ((Via.assoc ..).pre d).trans <|
    (Via.assoc ..).trans <| (p.post _).trans (compose ..)

  have hs := ultraSplit hK hC hv hJ hf (hg.pre m) hh
  obtain ⟨_, hr⟩ := r
  exact ⟨T, hT, hT', e, (hs.pre d).congr hr⟩

public theorem splitting : UltraSplitGap where
  exists_ultraSplit S _ _ _ _ _ _ _ _ _ _ _ hK :=
    assemble S (Ultrafilter.of_le atTop) hK

end OAI.NumberTheory.BSD.C08.Split
