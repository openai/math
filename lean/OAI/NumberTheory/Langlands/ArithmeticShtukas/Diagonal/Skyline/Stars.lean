module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline.Scripts
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline.Evening

/-!
# Storage compatibility in the sky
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
local notation "diag" => s.U.bdiag B
local notation "C" => s.U.brew (fun _ => B)
local notation "e" => Cloud.EmbOver.emb (echo p (fun _ => v))
local notation "di" => F.seq (Cloud.Emb.F diag)
local notation "ei" => s.root.seq (Cloud.Emb.F e)

local notation "family" => (fun _ : s.I => B)
local notation "bF" => Stage.Score.far (s := s) (fun _ => v)

theorem echo_ref_move (m : s.I → S.Move) (d : ℝ) {X} (a : Sb (G.F X)) :
    (e).sub (s.D.R.moveSb (s.U.cls m) ((skyWeather p z).cut d a)) =
      s.U.bsub family d (bF (s.root X)) (fun i =>
        w.cut d ((G.ctrl.run (m i)).wireSb a)) := by
  choose n hn using fun i => z.clear.move (m i)
  have hm : (e).Move (s.U.cls m) (s.U.bmove family n) :=
    echo_move p (fun _ => v) m n (fun i => voice_move z.laws z.sings (hn i))
  rw [hm.sub, sky_cut, echo_cut p (fun _ => v) (fun _ => z.sings)]
  refine (s.U.bsub_move family d (bF (s.root X)) (fun _ => w.cut d a) n).symm.trans ?_
  exact congrArg _ (funext fun i => (hn i d a).symm)

theorem weather_move (m : S.Move) :
    (skyWeather p z).Move m (s.U.cls fun _ => m) := by
  intro d X a
  apply (e).sub_injective
  rw [echo_ref_move, sky_cut, echo_cut p (fun _ => v) (fun _ => z.sings)]

theorem weather_support (r : S.Region) :
    (skyWeather p z).Supports r (s.U.cls fun _ => r) := by
  intro d X a ha m n h
  obtain ⟨m, rfl⟩ := s.U.cls_surjective m
  obtain ⟨n, rfl⟩ := s.U.cls_surjective n
  apply (e).sub_injective
  rw [echo_ref_move, echo_ref_move]
  apply s.U.bsub_congr_ae
  filter_upwards [(s.U.store_agree (fun _ => S) (fun _ => r) m n).mp h] with i hi
  exact congrArg (w.cut d) (ha hi)

omit [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}] in
theorem twin {I : Type} (U : UFrame I) (S : Store.{0})
    (r : I → S.Region) (m n : I → S.Move)
    (h : ∀ i, S.Twins (r i) (m i) (n i)) :
    (U.store fun _ => S).Twins (U.cls r) (U.cls m) (U.cls n) := by
  constructor
  · ultra with i; exact (h i).agree
  · ultra with i; exact (h i).inf

omit [Wires.ExtensionKit.{0,0}] in
theorem carries (r : s.I → S.Region) :
    p.replay.ex.Carries (s.U.cls r) (Sky.region (s := s) r) := by
  choose m n h using fun i => S.exists_twins (r i)
  refine ⟨_, _, _, _, (twin s.U S r m n h).agree, ?_, p.replay.move m, p.replay.move n⟩
  exact twin s.U s.D.S (fun i => s.U.cls fun _ => r i)
    (fun i => s.U.cls fun _ => m i) (fun i => s.U.cls fun _ => n i)
    fun i => twin s.U S _ _ _ fun _ => h i

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline
