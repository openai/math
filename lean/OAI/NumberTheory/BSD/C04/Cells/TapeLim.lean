module

public import OAI.NumberTheory.BSD.C04.Cells.Surj
public import OAI.NumberTheory.BSD.C04.Ambient.Model
public import OAI.NumberTheory.BSD.C02.Tape.Hub

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04

open C02 HeckeWeil.AR Filter Topology

section

variable {ι : Type} {C : ℝ} {s : ι → Scale} {K : ι → NF}
    (u : Ultrafilter ι) (H : ∀ i, Hub C (s i) (K i)) (X Y : ∀ i, Coord (s i))

abbrev TapeLim (w : ℝ) (k : ι → ℝ) :=
  FirstModel u (fun i => (H i).tapeCA (X i) w) k

/-- A full-column-rank table of vanishing price along the component ultrafilter. -/
structure TinyMatrix (u : Ultrafilter ι) (K : ι → NF) (X Y : ∀ i, Coord (s i)) where
  a : ∀ i, Tbl (X i) (Y i) ℂ
  r : ι → ℝ
  r_lim : Tendsto r u (𝓝 0)
  price : ∀ᶠ i in u, (a i).Price (K i) (r i)
  full : ∀ᶠ i in u, ∀ᶠ n in divF, Function.Injective (a i n).mulVec

variable {u H X} {w : ℝ} {k : ι → ℝ}

def AmbientModel.prim (M : TapeLim u H X w k) (p : Nat.Primes) (t : ℝ) : M.a.L :=
  M.r₁.lim fun i => (H i).prim (X i) w p t

lemma total_tapeCA {C : ℝ} {s : Scale} {K : NF} (H : Hub C s K)
    (X : Coord s) (w : ℝ) :
    total (H.tapeCA X w).L = X.vol K * max w 0 := by
  change len (⊤ : (H.T X w).Cut) = _
  rw [ShaFiniteness.Stage.Obj.len_top, H.vol, Coord.tape_rate]
  rfl

lemma tape_total_lim {v : ℝ}
    (hv : Tendsto (fun i => k i * (X i).vol (K i)) u (𝓝 v)) :
    Tendsto (fun i => k i * total ((H i).tapeCA (X i) w).L) u (𝓝 (v * max w 0)) :=
  (hv.mul_const _).congr fun _ => by rw [total_tapeCA, mul_assoc]

def tapeLim [UFree u] (H : ∀ i, Hub C (s i) (K i)) (X : ∀ i, Coord (s i))
    (w : ℝ) (he : Exhausts u K) (hk : ∀ i, 0 < k i)
    {v : ℝ} (hv : Tendsto (fun i => k i * (X i).vol (K i)) u (𝓝 v)) :
    TapeLim u H X w k :=
  firstModel he _ _ hk (tape_total_lim hv).isBoundedUnder_le

lemma AmbientModel.total_tape (M : TapeLim u H X w k)
    {v : ℝ} (hv : Tendsto (fun i => k i * (X i).vol (K i)) u (𝓝 v)) :
    total M.a.L = v * max w 0 :=
  tendsto_nhds_unique M.r₁.tendsto_top (tape_total_lim hv)

end

class TapeProjAPI where
  rad {ι} {u : Ultrafilter ι} {C} {s : ι → _} {K : ι → _}
      {H : ∀ i, Hub C (s i) (K i)}
      {X w w' k} (M : TapeLim u H X w k) (N : TapeLim u H X w' k)
      (p : Nat.Primes) (hle : w' ≤ w) : M.a.Surj N.a

  rad_push_lim {ι} {u : Ultrafilter ι} {C} {s : ι → _} {K : ι → _}
      {H : ∀ i, Hub C (s i) (K i)}
      {X w w' k} (M : TapeLim u H X w k) (N : TapeLim u H X w' k)
      (p : Nat.Primes) (hle : w' ≤ w) (x) :
    (rad M N p hle).push (M.r₁.lim x) =
      N.r₁.lim (fun i => ((H i).rad (X i) w w' p).map (x i))

  rad_ker {ι} {u : Ultrafilter ι} {C} {s : ι → _} {K : ι → _}
      {H : ∀ i, Hub C (s i) (K i)}
      {X w w' k} (M : TapeLim u H X w k) (N : TapeLim u H X w' k)
      (p : Nat.Primes) (hle : w' ≤ w) :
    (rad M N p hle).ker = M.prim p (w - w')

  rad_push_prim_self {ι} {u : Ultrafilter ι} {C} {s : ι → _} {K : ι → _}
      {H : ∀ i, Hub C (s i) (K i)}
      {X w w' k} (M : TapeLim u H X w k) (N : TapeLim u H X w' k)
      (p : Nat.Primes) (hle : w' ≤ w) (t : ℝ) :
    (rad M N p hle).push (M.prim p t) = N.prim p (t - (w - w'))

  rad_push_prim_of_ne {ι} {u : Ultrafilter ι} {C} {s : ι → _} {K : ι → _}
      {H : ∀ i, Hub C (s i) (K i)}
      {X w w' k} (M : TapeLim u H X w k) (N : TapeLim u H X w' k)
      {p q : Nat.Primes} (hpq : p ≠ q) (hle : w' ≤ w) (t : ℝ) :
    (rad M N p hle).push (M.prim q t) = N.prim q t

  proj {ι} {u : Ultrafilter ι} {C} {s : ι → _} {K : ι → _}
      {H : ∀ i, Hub C (s i) (K i)}
      {X Y : ∀ i, Coord (s i)} {w k} [UFree u] (P : TinyMatrix u K X Y)
      (M : TapeLim u H X w k) (N : TapeLim u H Y w k) :
    M.a.Surj N.a

  proj_push_lim {ι} {u : Ultrafilter ι} {C} {s : ι → _} {K : ι → _}
      {H : ∀ i, Hub C (s i) (K i)}
      {X Y : ∀ i, Coord (s i)} {w k} [UFree u] (P : TinyMatrix u K X Y)
      (M : TapeLim u H X w k) (N : TapeLim u H Y w k)
      (x : ∀ i, ((H i).T (X i) (w + P.r i)).Cut) :
    (proj P M N).push (M.r₁.lim
        fun i => ((H i).act (w + P.r i) w (Tbl.ident (X i) ℂ)).map (x i)) =
      N.r₁.lim (fun i => ((H i).act (w + P.r i) w (P.a i)).map (x i))

  proj_push_prim_le {ι} {u : Ultrafilter ι} {C} {s : ι → _} {K : ι → _}
      {H : ∀ i, Hub C (s i) (K i)}
      {X Y : ∀ i, Coord (s i)} {w k} [UFree u] (P : TinyMatrix u K X Y)
      (M : TapeLim u H X w k) (N : TapeLim u H Y w k)
      (p : Nat.Primes) (t : ℝ) :
    (proj P M N).push (M.prim p t) ≤ N.prim p t

  square {ι} {u : Ultrafilter ι} {C} {s : ι → _} {K : ι → _}
      {H : ∀ i, Hub C (s i) (K i)}
      {X Y : ∀ i, Coord (s i)} {w w' k} [UFree u] (P : TinyMatrix u K X Y)
      (M : TapeLim u H X w k) (N : TapeLim u H Y w k)
      (M' : TapeLim u H X w' k) (N' : TapeLim u H Y w' k)
      (p : Nat.Primes) (hle : w' ≤ w) :
    (proj P M' N').comp (rad M M' p hle) = (rad N N' p hle).comp (proj P M N)

namespace AmbientModel
export TapeProjAPI (rad rad_push_lim rad_ker rad_push_prim_self rad_push_prim_of_ne)
end AmbientModel

namespace TinyMatrix
export TapeProjAPI (proj proj_push_lim proj_push_prim_le square)
end TinyMatrix

end OAI.NumberTheory.BSD.C04
