module
public import OAI.NumberTheory.BSD.Cat.TensorBasic
public import OAI.NumberTheory.BSD.C08.Split.Represented
public import OAI.NumberTheory.BSD.C08.Split.RepairGap
public import OAI.NumberTheory.BSD.C08.Split.SyncGap
public import OAI.NumberTheory.BSD.C04.RLim.Basic
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Monoidal
public import OAI.NumberTheory.BSD.C06.Match.Wire
import OAI.NumberTheory.BSD.C08.Split.Extract
import OAI.NumberTheory.BSD.C08.Split.Realize
import OAI.NumberTheory.BSD.C08.Split.Remove
import OAI.NumberTheory.BSD.C08.Split.Lift
import OAI.NumberTheory.BSD.C06.Split.Slot
import OAI.NumberTheory.BSD.C06.Split.TransportLabel
import OAI.NumberTheory.BSD.C08.Slot.TransferLabel
import OAI.NumberTheory.BSD.C08.Slot.TransferOps
import OAI.NumberTheory.BSD.C06.Match.DescentTools
import OAI.NumberTheory.BSD.Cat.Ultra.LimitMore
import OAI.NumberTheory.BSD.Cat.Ultra.Square.Ops

/-!
# Splitting in the outer ultrapower

Start with a stage C admitting catalysts. D is a fixed
countably incomplete (on ℕ) rank ultrapower of C. We suppose:

    C --f→ D --g→ E --h→ B,

with f diagonal, g satisfying MapsSplit, h satisfying Descends.
Given induced arrows F,G,H of outer rank ultrapowers, their composite
then satisfies MapsSplit.

* Normalize input → represent by tests across F → realize
  by exact cocycles across F.
* Across G, split these exact cocycles. Weak limit splits the
  original cocycle after adding a positive spectator.
* H inherits Descends; use to remove spectator.
-/

open Filter

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Descends

variable {I : Type} {u : Ultrafilter I}
variable {E B E' B' : Stage}
variable [E.Tensor] [B.Tensor] [E'.Tensor] [B'.Tensor]
variable [B.Full] [B'.Full]
variable {R : Transport (fun _ : I => E) E'} [R.Exact] [R.Monoidal]
variable {S : Transport (fun _ : I => B) B'} [S.Exact] [S.Monoidal]
variable {h : AddFun E B} [h.Monoidal]
variable {H : AddFun E' B'} [H.Monoidal]

public theorem ultra (hd : h.Descends) (hR : R.Ultra u) (hS : S.Limit u)
    {r : Transport.Square (fun i => i) (fun _ => h) H R S} (hr : r.IsMonoidal) :
    H.Descends := by
  intro x y w
  obtain ⟨X, ⟨l⟩⟩ := hR.lift x
  obtain ⟨Y, ⟨m⟩⟩ := hR.lift y
  obtain ⟨W, hw⟩ := hR.cut_lift (l.tens m) w
  have k := hr.tens
    (r.compat_bottom (fun i => h.root (X i)) (H.root x) l)
    (r.compat_bottom (fun i => h.root (Y i)) (H.root y) m)
  have hw' := (k.relCut hw (fun i => ((h.root (X i)).tens (h.root (Y i))).rel_cut _)).mp
    (((H.root x).tens (H.root y)).rel_cut _)
  exact hw'.hasDescent hS (Eventually.of_forall fun i => hd _ _ (W i))

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Descends

namespace OAI.NumberTheory.BSD.C08.Split
open ShaFiniteness Stage

variable {I : Type} {u : Ultrafilter I}
variable {C C' : Stage}
variable {P : Transport (fun _ : I => C) C'} [P.Exact]

private theorem positive (hP : P.Ultra u)
    (hC : ∀ r : ℝ, 0 < r → ∃ X : C.Obj, X.vol = r)
    {x : C'.Obj} (hx : 0 < x.vol) :
    ∃ (X : I → C.Obj) (_ : P.Link X x), ∀ i, 0 < (X i).vol := by
  obtain ⟨Y, ⟨l⟩⟩ := hP.lift x
  have h (i) : ∃ (X : C.Obj) (f : Y i ⟶ₒ X), 0 < X.vol ∧
      (0 < (Y i).vol → Function.Bijective f) := by
    by_cases hi : 0 < (Y i).vol
    · exact ⟨_, (Y i).id, hi, fun _ => Function.bijective_id⟩
    obtain ⟨X, hX⟩ := hC 1 one_pos
    exact ⟨X, 0, by rw [hX]; exact one_pos, fun hy => (hi hy).elim⟩
  choose X f hX hf using h
  have he := (hP.toLimit.tendsto_vol_one l).eventually (lt_mem_nhds hx)
  obtain ⟨m, _⟩ := hP.exists_patch l f (he.mono hf) (.refl _)
  exact ⟨X, m, hX⟩

variable [C.Tensor] [C.TensorVol] [C'.Tensor] [P.Monoidal]

private theorem normalize (hP : P.Ultra u)
    (hC : ∀ r : ℝ, 0 < r → ∃ X : C.Obj, X.vol = r)
    {x : C'.Obj} (hx : 0 < x.vol) :
    ∃ (Y : I → C.Obj) (y : C'.Obj) (_ : P.Link Y y) (_ : Slot x y),
      ∀ i, (Y i).vol = 1 := by
  obtain ⟨X, l, hX⟩ := positive hP hC hx
  choose S hS using fun i => hC _ (inv_pos.mpr (hX i))
  have hY (i) : (X i ⊗ₒ S i).vol = 1 := by
    rw [TensorVol.vol_tens, hS, mul_inv_cancel₀ (hX i).ne']
  obtain ⟨y, m, _⟩ := get_link hP hY
  obtain ⟨p, _⟩ := hP.exists_relSlot l m (fun i => Slot.left _ _) hx
  exact ⟨_, y, m, p, hY⟩

variable {K : Type} [Group K] [MeasurableSpace K]

private theorem trivial_split [C.Full] {X : C.Obj} (hX : ¬0 < X.vol)
    (z : Label (X ⊗ₒ X).Cut K) :
    z.IsSplit := by
  have h := (not_lt.mp hX).antisymm X.vol_nonneg
  have e (U : (X ⊗ₒ X).Cut) : U = ⊤ :=
    HeckeWeil.AR.eq_of_len le_top (by simp [h, HeckeWeil.AR.len_nonneg])
  exact ⟨Label.const 1, Label.ext fun _ _ => (e _).trans (e _).symm⟩

variable [MetricSpace K] [CompactSpace K] [BorelSpace K] [IsTopologicalGroup K]

variable {D : Stage} [D.Full] [D.Tensor] [D.TensorVol]
variable {D' : Stage} [D'.Full] [D'.Tensor] [D'.TensorVol]
variable {E : Stage} [E.Full] [E.Tensor] [E.TensorVol]
variable {E' : Stage} [E'.Full] [E'.Tensor] [E'.TensorVol]
variable {B' : Stage} [B'.Full] [B'.Tensor] [B'.TensorVol]
variable {Q : Transport (fun _ : I => D) D'} [Q.Exact] [Q.Monoidal]
variable {R : Transport (fun _ : I => E) E'} [R.Exact] [R.Monoidal]
variable {g : AddFun D E} [g.Exact] [g.Monoidal] [g.Vol]
variable {G : AddFun D' E'} [G.Exact] [G.Monoidal] [G.Vol]
variable {H : AddFun E' B'} [H.Exact] [H.Monoidal] [H.Vol]
variable {q : Transport.Square id (fun _ => g) G Q R}

omit [D.TensorVol] in
private theorem endgame (hg : g.MapsSplit K) (hq : q.IsMonoidal) (hd : H.Descends)
    {v : D'.Obj} {z : Label (v ⊗ₒ v).Cut K} (hz : Represented Q z) :
    (H.comp G).SplitsLabel z := by
  obtain ⟨Y, y, m, p, Z, hy, hZ, hl⟩ := hz
  let a := G.root v
  apply (AddFun.splitsLabel_comp_iff ((a.tens a).rel_label z) H).mpr
  apply remove hd (G.slot p) (by rwa [AddFun.vol_obj])
  have k := q.compat_bottom (fun i => g.root (Y i)) (G.root y) m
  have hp := G.root_rel_slot p
  have k' := (hq.tens k k).bottom_relLabel hl
    (fun i => ((g.root (Y i)).tens (g.root (Y i))).rel_label _)
    ((hp.tens hp).label ((a.tens a).rel_label z))
  exact k'.isSplit (fun i => hg _ _ (hZ i))

variable [C.Full] [C.TensorFlat] [C.Rational] [MRP.Catalyst C]
variable [C'.Full] [C'.TensorVol] [C'.TensorFlat]
variable [D.TensorFlat] [D.Rational] [HasTower D]
variable [IsIsometricSMul K K] [IsIsometricSMul Kᵐᵒᵖ K]
variable [UFree u]
variable [_root_.OAI.NumberTheory.BSD.C08.Split.RepairGap]
  [_root_.OAI.NumberTheory.BSD.C08.Split.SyncGap]

variable {f : AddFun C D} [f.Exact] [f.Monoidal] [f.Vol]
variable {F : AddFun C' D'} [F.Exact] [F.Monoidal] [F.Vol]
variable {J : Transport (fun _ : ℕ => C) D} [J.Exact] [J.Monoidal]
variable {p : Transport.Square id (fun _ => f) F P Q}
variable {a : J.Accompanies f (fun _ => AddFun.id C)}
variable {v : Ultrafilter ℕ}

variable (hK : IsUnitary K)
variable (hC : ∀ r : ℝ, 0 < r → ∃ X : C.Obj, X.vol = r)
variable (hv : (v : Filter ℕ) ≤ atTop) (hJ : J.Ultra v) (ha : a.IsMonoidal)
variable (hP : P.Ultra u) (hQ : Q.Ultra u) (hp : p.IsMonoidal)
include hK hC hv hJ ha hP hQ hp

private theorem represents {x : C'.Obj} (hx : 0 < x.vol) {z : Label (x ⊗ₒ x).Cut K}
    (hz : z.IsCocycle) :
    Represented Q (((F.root x).tens (F.root x)).label z) := by
  obtain ⟨Y, y, m, t, hY⟩ := normalize hP hC hx
  have ht := F.root_rel_slot t
  have h := (ht.tens ht).label (((F.root x).tens (F.root x)).rel_label z)
  apply represented_of_slot (F.slot t)
  rw [← h.eq]
  have ht' := hz.slot t
  exact realize hQ hK ((((F.root y).tens (F.root y)).rel_label _).isCocycle ht')
    (testRepresented hv hJ ha hC hP hY ht' m hQ hp (F.root y))

public theorem maps (hg : g.MapsSplit K) (hq : q.IsMonoidal) (hd : H.Descends) :
    ((H.comp G).comp F).MapsSplit K := by
  intro x z hz
  by_cases hx : 0 < x.vol
  · exact (AddFun.splitsLabel_comp_iff (((F.root x).tens (F.root x)).rel_label z) _).mpr
      (endgame hg hq hd (represents hK hC hv hJ ha hP hQ hp hx hz))
  exact trivial_split (by rwa [AddFun.vol_obj]) _

end OAI.NumberTheory.BSD.C08.Split
