module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Cast
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.PadSteps
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Realize
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.StateBasic

/-!
# Building the movie
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet PP

section

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

variable {C : Sheet} [C.Length] {M : Meter W} {d : State W P E} {r : Rep M.Q C}
  (hd : d.Valid 1) (free : Free (d.play M) r)

include hd in
theorem Pads.ranks {k : Deck C W P} (hk : Pads d r k) : k.Ranks := by
  intro S s A hA
  rw [(hk (offset_width hA)).rk,hd.rk hA,one_mul]

include hd free

theorem deck_exists [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [Casting] :
    ∃ k, Pads d r k := by
  have one A : ∃ (F : C.Map (W.R P)) (_ : F.Total) (_ : F.PP),
      Width A → IsPad d r A F := by
    by_cases h : Width A
    · obtain ⟨F,t,p,rep,rk⟩ := free.extend (hd.atWidth M h) _ (Casting.cost M hd h)
      exact ⟨F,t,p,fun _ => ⟨rep,fun S => (rk S).trans (mul_comm ..)⟩⟩
    · obtain ⟨F,t,p,-⟩ := free.extend (hd.play M) 1 (fun _ => (one_mul _).symm)
      exact ⟨F,t,p,fun v => (h v).elim⟩
  choose F t p ok using one
  exact ⟨{pad := F,total := t,pp := p},fun A => ok A⟩

theorem records {k : Deck C W P} (hk : Pads d r k)
    {π : Projections W E} (spot : Spotlight d M π) :
    ∃ x : Movie k E, Records d r π x := by
  have s (u : Atom) (A) (hu : u.Valid) (hA : Width A) :
      ∃ f, Natural (k.pad A) (k.pad (u.go A)) f ∧ ∀ l, f (r.ob l) = d.atStep M u A l := by
    have h := hd.atStep M hu hA
    rw [← (hk hA).rep, ← (hk (hu.go hA)).rep] at h
    obtain ⟨η,e⟩ := free.trans _ _ h
    exact ⟨_,.of_trans η,e⟩
  have v (A B w v g b) (hA : Width A) (hv : Row v) :
      ∃ f, Natural (k.slot A B w) (k.slot A B w) f ∧
        ∀ l, f (r.ob l) = atView M π A B w v g b l := by
    have h := spot hA hv B w g b
    rw [← (hk hA).rep] at h
    obtain ⟨η,e⟩ := free.trans (k.slot A B w) (k.slot A B w) h
    exact ⟨_,.of_trans η,e⟩
  have : Nonempty (W.R P).Arr := ⟨Ob.id 0⟩
  have : Nonempty W.G.Arr := ⟨Ob.id 0⟩
  choose! f hf using s
  choose! p hp using v
  exact ⟨⟨f,p,
    fun hu _ hA => (hf _ _ hu hA).1,
    fun hA hv _ _ _ _ => (hp _ _ _ _ _ _ hA hv).1⟩,
    hk,fun hu _ hA => (hf _ _ hu hA).2,
    fun hA hv _ _ _ _ => (hp _ _ _ _ _ _ hA hv).2⟩

end

public theorem studio [Sight] [Casting] [Foundation] [Propagation] :
    Studio where
  make good hd ext ids free := by
    refine ⟨deck_exists hd free,fun k hk => ?_⟩
    obtain ⟨π,sharp,spot⟩ := Sight.see _ good hd
    obtain ⟨x,hx⟩ := records hd free hk spot
    exact ⟨π,x,hx,
      Propagation.all good ext (hk.ranks hd)
        (Casting.generate hd ids free) (Foundation.star hd free sharp hx)⟩

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
