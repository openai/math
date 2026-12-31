module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline.Scene
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline.Transfer

/-!
# Weather laws and singing in the sky
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline

open Filter
open scoped Ac Topology

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {σ : SpoolData K}
  {G H : Stock K S} {t : Tie G H} {O : Orchestra σ G H} {s : Stage σ S}
variable [Wires.ExtensionKit.{0,0}]
variable [Serre.Available.{0}] [Brew]
variable (p : s.Score O.motif)
variable {B : Cloud} {F : TFun K B.N} {w : Weather G H B F}
  {v : O.motif.Voice B F}
variable (z : Scene t w v)

omit [Serre.Available.{0}] [Brew] in
theorem dist_sub {A B : Cloud} (e : A.Emb B) {d : ℝ} {X} (a b : Sb (A.W.eval d X)) :
    dist (e.sub a) (e.sub b) = dist a b := by
  rw [Sb.dist_eq, Sb.dist_eq, Length.sbDist, Length.sbDist, ← e.sub_sup,
    ← e.sub_inf, e.sb_sub, e.sb_sub]

local notation "diag" => s.U.bdiag B
local notation "C" => s.U.brew (fun _ => B)
local notation "e" => Cloud.EmbOver.emb (echo p (fun _ => v))
local notation "di" => F.seq (Cloud.Emb.F diag)
local notation "ei" => s.root.seq (Cloud.Emb.F e)

theorem dist_cut (d : ℝ) {X} (a b : Sb (G.F X)) :
    dist ((skyWeather p z).cut d a) ((skyWeather p z).cut d b) =
      dist (w.cut d a) (w.cut d b) := by
  rw [sky_cut, sky_cut, ← dist_sub e, ref_cut p z, ref_cut p z]
  exact dist_sub diag _ _

theorem weather_laws : (skyWeather p z).Laws t where
  horizontal hd X a := (sky_cut p z _ (t.inc.sb a)).symm
  down h X a := by
    apply (e).sub_injective
    rw [sky_cut, sky_cut, (e).sub_push, (e).arr_down, ref_cut p z, ref_cut p z]
    rw [← z.clear.laws.down h, (diag).sub_push, (diag).arr_down]
    rfl
  short a := (z.clear.laws.short a).congr fun d =>
    congrArg (· / d) (dist_cut p z d _ _).symm

theorem weather_long : (skyWeather p z).Long :=
  fun a b => (z.long a b).congr fun d => congrArg (· / d) (dist_cut p z d a b).symm

omit [Serre.Available.{0}] [Brew] in
theorem emb_graph {D : Cloud} (k : B.Emb D) (d : ℝ) {X Y}
    (f : B.W.Mat (F X) (F Y)) :
    k.sub ((F.toAF.seq (B.W.eval d)).graphSb (B.W.coeff f d)) =
      ((F.seq k.F).toAF.seq (D.W.eval d)).graphSb (D.W.coeff (k.mat f) d) :=
  trace_graph k.extended d f

theorem sky_sings : O.Sings (skyWeather p z) p.base where
  graph f d := by
    apply (e).sub_injective
    rw [sky_cut, ref_cut p z, ← z.sings.graph, emb_graph, emb_graph]
    rw [show p.base.play f = p.fixed f from rfl, ref_mat]
    rfl
  col a d := (sky_cut p z d a).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline
