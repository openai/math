module
public import OAI.NumberTheory.EllipticRank.Flux.Stamp

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi Input.pair Input.pairShape Input.reg

variable {z : FQ.Input}

open Quote Stamp

section
variable (F : Frame) {a b c : Shape F.g}

def white (a : Shape F.g) (y : Bundle F.C b) (g : b.Hom c) : ℝ :=
  bid F y (a := a) (c := a.prod c)
    (fun _ => (LinearMap.fst _ _ _).prod (g.comp (LinearMap.snd _ _ _)))

/-- Predictor by three bids (`Stamp.ink` with constant probes). -/
def predict (d : Dye F a) : ℝ :=
  (white F a d.batch d.lock + white F a d.batch (c := a.prod d.trap)
    (d.out.prod d.lock)) / 2 -
  bid F d.batch (a := a) (c := a.prod d.trap) (fun _ =>
    ((LinearMap.fst _ _ _) + d.out.comp (LinearMap.snd _ _ _)).prod
      (d.lock.comp (LinearMap.snd _ _ _)))

end

/-- Cash minimum cost on a fixed probe would be probe height by Lipschitz;
  the boost only introduces the allowed factor. Get global PP prediction. -/
theorem prediction (m : Mill z) (r : Pool z) : r.Prediction m := by
  have := r.small
  refine ⟨★[F := z.f](fun _ => predict F), ?_⟩
  intro B d v
  let f : z.Ω ⟶ᵢ z.Map d.src B := opack (fun _ => d.out)
  let g : z.Ω ⟶ᵢ z.Map d.src d.trap := opack (fun _ => d.lock)
  have vv : v = ink d.batch f g := by standardize; rfl
  rw [vv]
  have he : Eligible d.batch r := by
    have := d.allowed
    standardize with this; exact this
  obtain ⟨sm,ok⟩ := aware d.batch f g m r d.fine he
  have e : mist d.batch f g m = fun _ => d.read m := by
    funext i
    rw [mist, show f i = d.out by standardize; rfl,
      show g i = d.lock by standardize; rfl]
    rfl
  rw [e] at ok
  obtain ⟨W,hW⟩ := ok.lower
  rw [meanRoll_const, Zone.travel_comm] at hW
  exact ⟨sm, (m.ht_change (d.read m) W).trans hW,
    by simpa [meanRoll_const] using ok.upper (d.read m)⟩
