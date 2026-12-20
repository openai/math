module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Deck
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Room

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
namespace Deck

/-- Initializing just the base. -/
theorem seed (F : Bay E (peak G))
    (b : Reads → Bit → E.Ray) (l : Legal b)
    (box : ∀ r s, (b r s).ZBox rawRad)
    (wave : ∀ r s, F.Wave (b r s) (b r (rev s))) :
    ∃ d : Deck E, d.base = b ∧ d.Box rawRad := by
  refine ⟨⟨F,fun t => b (ifst (isnd (ifst t))) (isnd t), by legal,?wave⟩,?_,fun _ => box _ _⟩
  · intros; simp; apply wave
  · funext r s; simp [base,readName]

theorem Box.atom {d : Deck E} (x : d.Box rawRad) (b q s i) :
    (d.atom b q s i).ZBox atomRad := by
  unfold Deck.atom a
  set X := d.x _ _
  have xb : X.ZBox rawRad := x _
  intro w
  refine ⟨xb.integral.bend (dial_whole _ _) w,?_⟩
  rw [Ray.bend_val]
  stage (X w) (X w) [xb w]
  simp only [hintCast_neg]
  rintro y _ _ _ ⟨_,a,b⟩
  exact abs_le.mp (effect_raw _ _ (abs_le.mpr ⟨a,b⟩))

def Ready (d : Deck E) :=
  ∃ d' : Deck E, d'.base = d.base ∧ d'.Box pathRad ∧ d'.Plays

/-- Complete deck from running sums (they form waves via Fold). -/
theorem ready {d : Deck E} (x : d.Box rawRad)
    (P : Bit → Page → Bit → ℕˢ → E.Ray) (l : Legal P)
    (box : ∀ b q s i, (P b q s i).ZBox pathRad)
    (zero : ∀ b q s, P b q s 0 = 0)
    (step : ∀ b q s i, P b q s (hval i+1) = P b q s (hval i) + d.atom b q s i) :
    Ready d := by
  have whole (b q s i) : (P b q s i).Whole (peak G) :=
    (box _ _ _ _).whole (by xtrop +cash) (by xrtrop +cash)
  have f (b q s) : Fold (peak G) (d.atom b q s) (P b q s) :=
    ⟨by legal,by legal, by rw [zero],fun _ _ => (whole ..).mild,fun _ => by rw [step]⟩
  let e : Deck E := {
    bay := d.bay
    tok := fun t => route _
      (d.base · (isnd t))
      (fun r => P (ifst r) (ifst (isnd r)) (isnd t) (hval (isnd (isnd r))))
      (ifst t)
    legal := by unfold route; legal
    wave := by
      intro t s; simp [route]; split
      · exact d.base_wave ..
      · exact ⟨(f ..).beam smallCard (f ..) (fun _ => (d.atom_wave ..).beam)
          _ (by standardize; omega),whole ..,whole ..⟩ }
  have eq : e.base = d.base := by
    funext r s; simp [e, base, route, readName]
  have path (b q s i) (h : i ≤ N) : e.path b q s i = P b q s i := by
    have : hval (endPos i) = i := by standardize with h; simpa
    simp [Deck.path, e, route, pathName,this]
  refine ⟨e,eq,?_,⟨?_,?_⟩⟩
  · intro t; dsimp [e, route]; split
    · exact (x _).mono (by xtrop +cash)
    · exact box _ _ _ _
  · intro b q s; rw [path _ _ _ _ (by standardize; omega),zero]
  · have ea : e.atom = d.atom := by unfold atom a Deck.x; rw [eq]
    intro b q s i
    rw [path _ _ _ _ (by standardize; omega),path _ _ _ _ (by standardize; omega),step,ea]

variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}

@[internal] private def back (v : Bank) (n : ℕˢ) : Bank :=
  ★[k := N](if h : n < k then ⟨n,h⟩ else v)

/-- Build programs via `Writes` (fixed room). -/
theorem write {d : Deck (room Ω pos)} {O} (st : Stack O V) (w : Writes O)
    (x : d.Box rawRad) : Ready d := by
  let v : Bank := Classical.ofNonempty
  have := fits_page.test
  let work (t : Bit ×ᵢ Page ×ᵢ Bit ×ᵢ Ω) (n : ℕˢ) : V.Flag :=
    d.atom (ifst t) (ifst (isnd t)) (ifst (isnd (isnd t))) (back v n)
      (isnd (isnd (isnd t)))
  obtain ⟨X,l,box,zero,step⟩ := w _ st _ N atomRad
    (by unfold iterCap; xtrop +cash) (by xtrop +cash) (by xtrop +cash)
    work (by unfold work; legal) (fun t n => x.atom ..)
  refine ready x (fun b q s n =>
    ⟨fun y => X (ipair b (ipair q (ipair s y))) n,by legal⟩)
    (by legal) ?_ ?_ ?_
  · intro b q s n
    exact Ray.ZBox.mono (fun _ => box ..) (by xtrop +cash)
  · intros; ext1; funext; exact zero _
  · intro b q s i; ext1; funext y
    have : back v (hval i) = i := by standardize; simp [i.isLt]
    dsimp [labEval]
    rw [step _ _ (by standardize; omega)]
    simp [work,this]
    rw [show isnd (isnd (isnd (ipair b (ipair q (ipair s y))))) = y by simp]

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
