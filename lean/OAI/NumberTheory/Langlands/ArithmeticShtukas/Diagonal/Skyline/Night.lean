module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline.Stars
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline.Floor

/-!
# Skyline kit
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

def sky (z : Scene t w v) : Sky s G H where
  w := skyWeather p z
  floor := floor p
  exp := p.replay
  Desc := desc p

theorem sees {C : s.I → Cloud} {J : ∀ i, TFun K (C i).N}
    (r : ∀ i, Weather G H (C i) (J i)) (m : ∀ i, O.motif.Voice (C i) (J i))
    (h : ∀ i, O.Sings (r i) (m i)) :
    p.Sees r m (sky p z) (echo p m) where
  mat := echo_mat p m
  move x y hm := echo_move p m x y fun i => voice_move z.laws (h i) (hm i)
  cut d _ a := (congrArg _ (sky_cut p z d a)).trans (echo_cut p m h d a)
  read := echo_read p m h

theorem replay_sees :
    p.Sees (fun _ => skyWeather p z) (fun _ => p.base) (sky p z) p.replay.ex.over :=
  sees p z (fun _ => skyWeather p z) (fun _ => p.base)
    (fun _ => sky_sings p z)

theorem sky_laws [H.Sound] : (sky p z).Laws t where
  weather := weather_laws p z
  long := weather_long p z
  move := weather_move p z
  support := weather_support p z
  floor := floor_laws p z.tie z.laws z.clear.laws z.sings
  fixed hd _ _ f := voice_ho z.laws (sky_sings p z) (weather_laws p z) hd f
  carries := carries p
  respects := respects p
  coverage := coverage p
  expand_cut := (replay_sees p z).cut
  expand := (replay_sees p z).read

theorem covered [H.Sound] : p.Covered t (sky p z) where
  laws := sky_laws p z
  rays r m h := ⟨_, sees p z r m h⟩
  fixed _ _ _ := rfl
  repeat_mat := p.replay_mat

omit [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] in
theorem proved : SkylineKit where
  cover tie clear long laws sings p := ⟨_, covered p ⟨tie, clear, long, laws, sings⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline
