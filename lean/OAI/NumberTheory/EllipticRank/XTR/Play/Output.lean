module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Accent

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}

variable {I : NSA.Obj.{0}} [HFinite I]

/-- Get sample from lanes, compatible with relay. -/
structure Sampling (act : HPerm (Packet I) → HPerm Ω) where
  roll : Lane I lanes → Ω
  legal : Legal roll
  mean {H : Scale} (t : Ω → H.R) (l : Legal t) :
    ravg (fun x => t (roll x)) = ravg t
  follows (g x) : roll (relay g x) = act g (roll x)

attribute [legal] Sampling.legal

variable {act : HPerm (Packet I) → HPerm Ω}

omit [Deep G] in
theorem Sampling.score (r : Sampling act) (X Y : (room Ω pos).Ray) (a) :
    (ravg (fun x => (X (r.roll x)).tail (Y (r.roll x)) a ^2)) / V.dim =
      X.tail2 Y a := by
  unfold Ray.tail2 Lab.mean; rw [room_mass]
  rw [r.mean (fun w => (X w).tail (Y w) a ^2) (by legal)]

theorem Sampling.d (r : Sampling act) (g) (X Y : (room Ω pos).Ray)
    (e : X.pull (act g) ≈ᵣ[aim G] Y) :
    accuracy.Tiny (ravg (fun x => (X (r.roll (relay g x))).d (Y (r.roll x)) ^2) / V.dim).val := by
  have eq : ravg (fun x => (X (r.roll (relay g x))).d (Y (r.roll x)) ^2) / V.dim =
      (X.pull (act g)).d2 Y := by
    unfold Ray.d2 Lab.mean; rw [room_mass]
    conv_rhs => rw [← r.mean _ (by legal)]
    congr 2
    funext x; rw [r.follows]; rfl
  rw [eq]; rtrop

/-- Output requirement at given menu. -/
def Show (P : Recipient C) (menu : Menu I) :=
  ∃ (V : C.Obj) (ok : V.Sub → Prop) (cert : Cert V accuracy certRadius lanes menu),
    P V ok ∧ 0 < V.dim ∧ ∀ v l t, ok ((cert.flag v l).cut t)

namespace Deck

/-- Cert from final-deck properties. -/
theorem output {P : Recipient C} {menu : Menu I} {e : Seats I}
    {d : Deck (room Ω pos)} {f : Fuel} {ok : V.Sub → Prop}
    (l : d.Late f) (free : d.Free) (box : d.Box maxRad)
    (want : P V ok) (safe : d.Safe (fun _ => ok))
    (h : Seating e) (ac : d.Accent e menu act) (r : Sampling act) :
    Show P menu := by
  refine ⟨V,ok,?_,want,pos,?_⟩
  · exact {
      flag := fun v x => d.field e f v (r.roll x)
      legal := by legal
      zero x := by rw [field, ite_eq_left rfl]; rfl
      box _ _ := box.field ..
      law := by
        intro v w a mv mw ma
        rw [r.score]
        exact l.field free h mv mw ma
      cov := fun _ g => r.d (sew g) _ _
        ((l.rotates e g _ (ac.rotate g) _).mono (by rtrop))
      keep_pos := fun s g m k => r.d g _ _
        (by simpa only [sign_plus] using l.keeps e (act g) s plus (ac.plus g m s k))
      keep_neg := fun s g m k => r.d g _ _
        (by simpa only [sign_minus] using l.keeps e (act g) s minus (ac.minus g m s k))
    }
  · intro v x t; exact safe.field e f v _ t

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
