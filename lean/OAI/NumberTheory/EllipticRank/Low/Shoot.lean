module
public import OAI.NumberTheory.EllipticRank.Low.Spool
public import OAI.NumberTheory.RankCircuits.HX.DimPi

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable

variable {r : Reel}

def Quick (q : Compiler r.C) (D : ℝˢ) {a} (U : r.C.Zone a) : Prop :=
  q.Fast (fun _ => D) (fun _ : Probe.solo => U)

theorem Quick.fast {q : Compiler r.C} {D} {a} {U : r.C.Zone a} (h : Quick q D U)
    {I : NSA.Obj.{3}} : q.Fast (fun _ => D) (fun _ : I => U) :=
  Compiler.Fast.pull h (fun _ => std PUnit.unit)

structure Shoot (q : Cold r.C) where
  low : Oracle.Low r.L
  thin : Oracle.Thin r.G.v
  n : ℕˢ
  npos : 0 < n
  long : 1 ≺ₐ[r.L.v] (n : ℝˢ)
  mod : r.G.Mod n
  short : (n : ℝˢ) ≼ q.A
  start : ℝˢ
  nonneg : 0 ≤ start
  start_ok : start ≼ q.A
  num : Quick q.toCompiler start r.tape.num
  den : Quick q.toCompiler start r.tape.den

  unit : r.G.R
  pos : 0 < unit
  width : r.L.Mod (r.tape.dim / unit).val

abbrev edgeWall (J : NSA.Obj.{0}) (U : r.C.Zone r.tape.wire)
    (e : U = r.tape.num ∨ U = r.tape.den) : Wall r r.C J where
  get a _ := edge a U
  legal_get := by legal
  image f _ := Zone.image_le_iff.mpr (baseTakes f U e)
  prod a b _ := prod_edge a b U
  pi _ hA := pi_edge _ hA U

abbrev bay (a : r.sig.Wire) : r.C.Obj :=
  ⟨core a,edge a r.tape.num,edge a r.tape.den,edge_mono a r.tape.le⟩

@[legal] theorem legal_bay : Legal (@bay r) := by unfold bay; legal

namespace Shoot

variable {q : Cold r.C} (s : Shoot q)

abbrev J := HFin s.n

instance small : r.G.Small s.J := Scale.small_hFin s.mod

instance : Nonempty s.J := by
  unfold J
  generalize hu : s.n = n
  have h : 0 < n := hu ▸ s.npos
  standardize with h
  exact ⟨⟨0,h⟩⟩

def count : r.G.R := r.G.res s.n

theorem count_pos : 0 < s.count := by
  simpa [count,J] using (Scale.small_card_pos r.G s.J)

abbrev hall : Hall r where
  B := r.C
  J := s.J
  n := edgeWall _ _ (.inl rfl)
  d := edgeWall _ _ (.inr rfl)
  le a _ := (bay a).le

def meter : Tune r.G r.L where
  le := r.le
  unit := s.count * s.unit
  pos := mul_pos s.count_pos s.pos
  total := s.count * s.unit
  total_pos := mul_pos s.count_pos s.pos
  idx := s.J

abbrev tune : Tune r.G r.L where
  le := r.le
  unit := s.unit
  pos := s.pos
  total := (s.meter.zoom ⊤).unit
  total_pos := (s.meter.zoom ⊤).pos
  idx := s.J

theorem meter_span (X : r.G.R) (x : r.L.R) :
    s.meter.Span (s.count * X) x ↔ s.tune.Span X x := by
  change ((s.count * X / (s.count * s.unit)).val =ₐ[r.L.v] x.val) ↔ _
  rw [mul_div_mul_left _ _ (ne_of_gt s.count_pos)]
  rfl

theorem bay_size (a : r.sig.Wire) : s.tune.Fits (bay a).dim := by
  let I := Cable.J a
  have fit : s.tune.Fits (r.G.res (hcard I) * r.tape.dim) := by
    unfold Tune.Fits
    rw [mul_div_assoc]
    change r.L.Mod (r.G.res (hcard I) * (r.tape.dim / s.unit)).val
    rtrop [r.L.small_mod I,s.width,r.le]
  apply fit.of_le (bay a).dim_nonneg
  have leak (X : r.C.Obj) : X.dim = X.num.leak X.den := by
    rw [Zone.leak,inf_eq_right.mpr X.le]; rfl
  rw [leak,leak r.tape]
  refine (Zone.leak_image_le _ _ (plug a)).trans ?_
  rw [Zone.leak_pi (fun _ : I => r.tape.num) (fun _ => r.tape.den),Scale.sum_const]

theorem sum_const (X : r.G.R) : Scale.sum (fun _ : s.hall.J => X) = s.count * X := by
  rw [Scale.sum_const]
  change r.G.res (hcard (HFin s.n)) * X = r.G.res s.n * X
  rw [hcard_hFin]

instance : Sized s.hall s.meter where
  fits a := by
    rw [Hall.box,Obj.dim_pi (s.hall.room a)]
    change s.meter.Fits (Scale.sum (fun _ => (bay a).dim))
    rw [s.sum_const]
    exact ((s.meter_span _ _).mpr (s.bay_size a).span).fits

theorem thin_slice {X : r.G.R} (fit : s.tune.Fits X) : s.meter.Span X 0 := by
  change (X / (s.count * s.unit)).val =ₐ[r.L.v] (0 : r.L.R).val
  rw [mul_comm,← div_div]
  change r.L.Mod (X / s.unit).val at fit
  unfold count
  rtrop [s.long,s.mod,r.le]

end Shoot
