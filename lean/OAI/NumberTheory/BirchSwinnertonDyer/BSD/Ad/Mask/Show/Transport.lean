module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Mask.Ticket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.PhaseW
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Energy

/-!
# Reciprocal transport
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Mask

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace Show
open CAT World

variable (s : Show)

abbrev row : s.S.Space s.Floor :=
  s.pack ◂ₛ ((s.S.bank s.X ⊗ₛ (0 : s.S.Space (s.S.fullReg (s.A×s.B)))) ⊗ₛ s.S.bank s.A)

abbrev Loft := s.S.Neb s.row

def check (u : s.In) : s.Loft :=
  s.pack ◂ₛ (u ⊗ₛ (s.S.beacon s.A 0).neb)


private theorem courier {S : World} {A : Slot} [Live A] {p q : S.Space A}
    {ι : Type} [Nonempty ι] (x : ι → S.Neb p) (y : ι → S.Neb q)
    {d : ℕ → Direction (Core S.e A)} {t : ℕ → ℝ}
    (h : ∀ i, (x i).val.drift d t = (y i).val) :
    ∃ f : S.Neb p → S.Neb q, W.Contracts f ∧ ∀ i, f (x i) = y i := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have s : (p.drift d t).Same q := ((x i).same.drift d t).symm.trans (by rw [h]; exact (y i).same)
  refine ⟨Neb.rebase s ∘ Neb.drift d t,
    ((Neb.preserves_rebase s).contracts (Neb.isometry_rebase s)).comp
      ⟨Neb.lipschitz_drift d t,fun _ z => Neb.j_drift _ z d t⟩,
    fun j => Neb.ext (h j)⟩

theorem check_iso : Isometry s.check := by
  apply Isometry.of_dist_eq
  intro x y
  unfold check
  rw [(Neb.isometry_perm s.pack).dist_eq,Neb.dist_def,Neb.dist_def,Neb.val_ten,
    Neb.val_ten,Space.edist_ten_right]

theorem seat_iso : Isometry s.seat := by
  apply Isometry.of_dist_eq
  intro x y
  rw [seat,seat,Sky.dist_fog,Sky.dist_ten_right]

theorem check_preserves : W.Preserves s.check :=
  ⟨s.check_iso.continuous, fun h =>
    (Neb.preserves_perm s.pack).disk (Neb.preserves_ten.disk h (W.isDisk_const _))⟩

theorem seat_preserves : W.Preserves s.seat :=
  ⟨s.seat_iso.continuous, fun h =>
    (Sky.preserves_fog s.B 1).disk (Sky.preserves_ten.disk h (W.isDisk_const _))⟩

theorem curtain :
    ∃ K : s.In → s.Data → Prop, ∃ F : s.In → s.Out,
      (∀ n, K (s.ticket n) (s.guest n)) ∧
      (∀ {t : ℝ} {u v x y}, t ∈ Set.Icc (0:ℝ) 1 → K u x → K v y →
        K (mix t u v) (mix t x y)) ∧
      (∀ {u x}, ContinuousOn u W.edge → ContinuousOn x W.edge →
        (∀ z ∈ W.edge, K (u z) (x z)) →
        K (W.center u) (W.center x)) ∧
      W.Contracts F ∧
      (∀ {u x}, K u x → F u = s.seat x) := by
  obtain ⟨d,e,h⟩ := s.transport
  obtain ⟨p,hp,kp⟩ := courier (s.check ∘ s.ticket) (s.seat ∘ s.guest) (d:=d) (t:=s.stride)
    (fun n => (h n).1)
  obtain ⟨q,hq,kq⟩ := courier (s.seat ∘ s.guest) (s.check ∘ s.ticket) (d:=e) (t:=s.stride)
    (fun n => (h n).2)
  refine ⟨fun u x => p (s.check u) = s.seat x ∧ q (s.seat x) = s.check u,
    p ∘ s.check,fun n => ⟨kp n,kq n⟩,?_,?_,
    hp.comp (s.check_preserves.contracts s.check_iso),fun k => k.1⟩
  · rintro t u v x y ht ⟨u₁,u₂⟩ ⟨v₁,v₂⟩
    rw [s.check_iso.catMix,s.seat_iso.catMix]
    constructor
    · rw [hp.map_mix hq ht,u₁,v₁]
      · rw [u₁,u₂]
      · rw [v₁,v₂]
    · rw [hq.map_mix hp ht,u₂,v₂]
      · rw [u₂,u₁]
      · rw [v₂,v₁]
  · intro u x hu hx k
    rw [s.check_preserves.map_center hu,s.seat_preserves.map_center hx]
    have tu := s.check_iso.continuous.comp_continuousOn hu
    have tx := s.seat_iso.continuous.comp_continuousOn hx
    constructor
    · rw [hp.map_center hq tu]
      · exact (W.center_congr tx (fun z hz => (k z hz).1.symm)).symm
      · intro z hz; rw [Function.comp_apply,(k z hz).1,(k z hz).2]
    · rw [hq.map_center hp tx]
      · exact (W.center_congr tu (fun z hz => (k z hz).2.symm)).symm
      · intro z hz; rw [Function.comp_apply,(k z hz).2,(k z hz).1]

end Show
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Mask
