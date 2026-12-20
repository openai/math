module

public import OAI.NumberTheory.BSD.C09.Vol.SectionAPI
public import OAI.NumberTheory.BSD.C09.Vol.Regular
public import OAI.NumberTheory.BSD.C09.Vol.Box

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C09
open Filter Topology
open HeckeWeil.AR

class VolumeAPI : Prop where
  len_opp {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
      {T : Kernel A G} [T.Sound] {ι : Type} [Fintype ι] (a : Arena T ι)
      {P : PGraph G ι} {p : ι → Profile G} (hP : P.Regular T.cost)
      (hp : ∀ i, T.cost.Regular (p i)) :
      len (a.opp P p) = T.volume P (fun i => P.eff a.w i - (p i).mass)
  call_opp_tr {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
      {T : Kernel A G} [T.Sound] {ι : Type} [Fintype ι] (a : Arena T ι)
      (P : PGraph G ι) {p : ι → Profile G}
      (hp : ∀ i, T.cost.Regular (p i)) (x : ℝ) (z : Z G) :
      a.X.D.callOn (a.opp P (fun i => (p i).tr z)) (-(x * z.freq)) =
       z.freq * T.volume (P.aug (fun i => star (p i)))
         (Sum.elim (fun i => P.eff a.w i - (p i).mass) (fun _ => x - ∑ i, (p i).comass))
  call_inf_opp_tr {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
      {T : Kernel A G} [T.Sound] {ι : Type} [Fintype ι] (a : Arena T ι)
      {U : a.X.Cut} (h : a.X.Clear U) (P : PGraph G ι) {p : ι → Profile G}
      (hp : ∀ i, T.cost.Regular (p i)) (x : ℝ) (z : Z G) :
      a.X.D.callOn (U ⊓ a.opp P (fun i => (p i).tr z)) (-(x * z.freq)) =
       z.freq * len ((U ⊗ₛ ⊤) ⊓ (a.snoc x).sec (P.aug (fun i => star (p i))))

  volume_boxed {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
      (T : Kernel A G) [T.Sound] {ι : Type} [Fintype ι]
      {P : PGraph G ι} (hP : P.Regular T.cost) :
      Boxed (T.volume P)
  volume_secant_le {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
      (T : Kernel A G) [T.Sound] {ι : Type} [Fintype ι]
      [DecidableEq ι] {P : PGraph G ι} (hP : P.Regular T.cost)
      (k : ι → ℝ) (i : ι) {t : ℝ} (ht : 0 ≤ t) :
      T.volume P (k + Pi.single i t) - T.volume P k ≤
       t * T.volume (P.sub (Subtype.val : {j // j ≠ i} → ι)) (k ∘ Subtype.val)
  volume_convex {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
      (T : Kernel A G) [T.Sound] {ι : Type} [Fintype ι]
      [DecidableEq ι] {P : PGraph G ι} (hP : P.Regular T.cost)
      (k : ι → ℝ) (i : ι) :
      ConvexOn ℝ Set.univ (fun t : ℝ => T.volume P (k + Pi.single i t))
  volume_tendsto {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
      (T : Kernel A G) [T.Sound] {ι : Type} [Fintype ι]
      {P : ℕ → PGraph G ι} {Q : PGraph G ι}
      (hP : ∀ n, (P n).Regular T.cost) (hQ : Q.Regular T.cost)
      (hm : ∀ i j, Monotone (fun n => P n i j))
      (ht : ∀ i j z, Tendsto (fun n => P n i j z) atTop (𝓝 (Q i j z)))
      {k : ℕ → ι → ℝ} {c : ι → ℝ} (hk : Tendsto k atTop (𝓝 c)) :
      Tendsto (fun n => T.volume (P n) (k n)) atTop (𝓝 (T.volume Q c))
  uniform_opp {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
      (T : Kernel A G) [T.Sound] {ι : Type} [Fintype ι]
      (x : ℝ) {p q : ι → Profile G}
      (hp : ∀ i, T.cost.Regular (p i)) (hq : ∀ i, T.cost.Regular (q i))
      (hq' : ∀ i, (q i).Inside (p i)) (ε : ℝ) (hε : 0 < ε) :
      ∃ C ≥ 0, ∀ (a : Arena T ι) (P : PGraph G ι) (r : ι → Profile G),
      P.Regular T.cost → (∀ i, T.cost.Regular (r i)) →
      a.X.D.callOn (a.opp P r ⊓ a.slots p) (-x) ≤
       T.volume (P.aug (fun i => star (q i)))
         (Sum.elim (fun i => P.eff a.w i - (q i).mass - (r i).mass)
           (fun _ => x - ∑ i, (q i).comass))
       + ε * len (a.opp P r) - C * a.X.price (a.opp P r)

end OAI.NumberTheory.BSD.C09

namespace OAI.NumberTheory.BSD.C09.Arena

export BSD.C09.VolumeAPI (len_opp call_opp_tr call_inf_opp_tr)

end OAI.NumberTheory.BSD.C09.Arena

namespace OAI.NumberTheory.BSD.Kernel

export BSD.C09.VolumeAPI (volume_boxed volume_secant_le volume_convex volume_tendsto uniform_opp)

end OAI.NumberTheory.BSD.Kernel

namespace OAI.NumberTheory.BSD.C09.Arena
open HeckeWeil.AR

variable [VolumeAPI] {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
  {T : Kernel A G} [T.Sound] {ι : Type} [Fintype ι] (a : Arena T ι)

theorem call_opp (P : PGraph G ι) {p : ι → Profile G}
    (hp : ∀ i, T.cost.Regular (p i)) (x : ℝ) :
    a.X.D.callOn (a.opp P p) (-x) =
      T.volume (P.aug (fun i => star (p i)))
        (Sum.elim (fun i => P.eff a.w i - (p i).mass) (fun _ => x - ∑ i, (p i).comass)) := by
  simpa using a.call_opp_tr P hp x 1

end OAI.NumberTheory.BSD.C09.Arena
