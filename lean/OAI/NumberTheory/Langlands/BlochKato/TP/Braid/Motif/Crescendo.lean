module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Braid.Cadence
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Siphon
public import OAI.NumberTheory.Langlands.BlochKato.TP.Braid.Endorse

/-! # The comparison -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Studio
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {R : Rates K}
variable {D : Cadre K} {dye : D.Pigment}
namespace Braid
variable (B : Braid D dye) (T : TanShift D.E)


namespace Motif
variable {B} {z n A : ℕ} [NeZero n] (s : B.Motif z n A)
variable {d : ℕ →₀ Pole K}
variable (he : D.Equipped R)

include he
theorem iso (hd : d z = 0) :
    ∃ e : (Bool → (B.keys.cloud T d).tame) ≃ₗ[T.target.R] (B.cloud T d).tame,
      ∀ x, (e x).val = s.beta T d fun i => (x i).val := by
  obtain ⟨rev,ker⟩ := s.backward T hd (B.alto_rank T he d)
  have inj : InjOn (s.beta T d) (B.twin T d).tame := by
    intro x hx y hy e
    exact sub_eq_zero.mp (ker _ (ACloud.pi_eval _ ((B.twin T d).tame.sub_mem hx hy))
      (by rw [map_sub,e,sub_self]))
  have fin : (B.cloud T d).rank ≠ ⊤ := by rw [B.bass_rank T he]; exact ENNReal.ofReal_ne_top
  have lift := (B.cloud T d).surjective_of_finite (B.twin T d) (s.beta T d) fin zero_lt_one
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (rev 1)) inj
  let g : (B.twin T d).tame →ₗ[T.target.R] (B.cloud T d).tame :=
    (s.beta T d).restrict fun _ hx => (B.cloud T d).tame.add_mem
      ((s.lip hd false).tame T (ACloud.pi_eval _ hx false))
      ((s.lip hd true).tame T (ACloud.pi_eval _ hx true))
  refine ⟨(ACloud.piFinite _).symm.trans (LinearEquiv.ofBijective g ?_),fun _ => rfl⟩
  constructor
  · exact fun x y h => Subtype.ext (inj x.prop y.prop (congrArg Subtype.val h))
  · intro y
    obtain ⟨x,hx,h⟩ := lift y.prop
    exact ⟨⟨x,hx⟩,Subtype.ext h⟩

variable (ok : dye.OK) (sg : D.ScalarGood B.sm)
include ok sg s
theorem liftFugue : Nonempty (B.Fugue T z n (B.volume n A)) := by
  refine ⟨{
    beta := s.beta T
    rise := ?_
    forward := ?_
    reverse := fun hd => (s.backward T hd (B.alto_rank T he _)).1
    inj := fun hd => (s.backward T hd (B.alto_rank T he _)).2
    iso := s.iso T he
    f := fun d => s.note d false
    g := fun d => s.note d true
    lat := fun hd _ => (B.alto _).duet_lat (B.bass _) T _ _ (s.lip hd false) (s.lip hd true) _ rfl rfl
    proj := fun hd x => by
      rw [map_add,← (s.lip hd false).map_proj,← (s.lip hd true).map_proj]
      rfl
    residue := fun hd k _ => s.residue hd k
  }⟩
  · intro d v hd hv h l x
    have p (i y) : B.rise T d v ((B.alto d).map (B.bass d) T (s.note d i) y) =
        (B.alto v).map (B.bass v) T (s.note v i) (B.keys.rise T d v y) := by
      obtain ⟨a,rfl⟩ := (B.alto d).proj_surjective T y
      rw [(s.lip hd i).map_proj,(B.rehearsal_keys he sg).rise_proj T h l,
        (s.lip hv i).map_proj,(B.rehearsal_strings he ok).rise_proj T h l]
      congr 1
      rw [← T.extend_comp_apply,← T.extend_comp_apply]
      have f : D.boost .elliptic d v ∘ₗ s.note d i = s.note v i ∘ₗ D.boost .simple d v :=
        LinearMap.ext (s.boost hd hv l i)
      rw [f]
    exact (map_add _ _ _).trans (congrArg₂ (·+·) (p false (x false)) (p true (x true)))
  · intro d hd H hH r hr
    rw [ProLattice.cloud_ball _ T (by positivity)]
    have p := s.forward T hd (B.pre_vol n A) hH r.toNNReal
    rwa [Real.coe_toNNReal _ hr] at p

end Motif
end Braid
end OAI.NumberTheory.Langlands.BlochKato.TP
