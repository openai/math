module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.NoethCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.BoxPush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Left
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Coord
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Generator

/-!
Étale extension by zero. Finite direct image.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

set_option autoImplicit false

public section

namespace BSD.Moon.Box

open Land Plate

variable {X Y : Land} {f : Y ⟶ X} {A : Box Y} {B : Box X}

/-- Extension by zero along an étale map preserves noetherianity. -/
protected theorem Noeth.left (a : Noeth A) (hf : Et f) : Noeth (left hf A) := by
  refine Noeth.by_fiber_gen hf.ft hf.lqf (toLeft hf A) (fun _ => a.pull) ?_ (𝟙 _)
  intro x S m t
  revert S
  induction x,t using left_ind hf with
  | zero => exact fun S _ => S.zero_mem
  | add _ _ _ ih jh => exact fun S m => S.add_mem (ih S m) (jh S m)
  | single y t => exact fun _ m => m y rfl t

theorem RawCocart.noeth {u : A.raw (pull f B)} (h : RawCocart f u)
    (hf : Et f) (a : Noeth A) :
    Noeth B :=
  (a.left hf).of_epic ((rawCocartLeft hf A).desc_bij h).epic

theorem RawCart.noeth {u : (pull f B).raw A} (h : RawCart f u)
    (hf : FinMap f) (a : Noeth A) :
    Noeth B :=
  Noeth.by_fiber_sep hf.ft hf.lqf u (fun _ => a.pull)
    (h.uc_zero hf.proper.uc) (𝟙 _)

/-- Finite direct image preserves noetherianity. -/
protected theorem Noeth.push (a : Noeth A) (hf : FinMap f) :
    Noeth (push f A) :=
  (cartPush f A).noeth hf a

/-! ### Epimorphism theorem -/

variable {n : ℕ}

private theorem cyclic (a : A.RawSingle 0) (s : A.sec) (z : n • s = 0) :
    ∃ u : (constant Y (ZMod n)).raw A,
      u.Closed 0 ∧ ∀ y, u y (1 : ZMod n) = s y := by
  let l := ZMod.lift n ⟨zmultiplesHom _ s, show (n : ℤ) • s = 0 by simpa⟩
  let t := A.sec.ofSingle 0 l (fun _ => a.sec _) (fun _ => a.sec.d _)
  refine ⟨const.lift _ (DG.iHom.ofHom t),
    ⟨(const.lift _).deg₀ (DG.iHom.deg_ofHom _),
      (const.lift _).cycle (DG.iHom.cycle_ofHom _)⟩,fun y => ?_⟩
  have e : l 1 = s := by
    unfold l; rw [← Int.cast_one,ZMod.lift_coe]
    exact one_smul ℤ s
  exact DFunLike.congr_fun e y

/-- Epimorphism from an étale extension by zero of a cyclic group
(any prescribed modulus killing B; possibly zero modulus). -/
theorem Noeth.epi (h : Noeth B) (a : B.RawSingle 0)
    (k : ∀ x (t : B.stalk x), n • t = 0) :
    ∃ (Y : Land) (f : Y ⟶ X) (hf : Et f), SepMap f ∧
      ∃ u : (left hf (constant Y (ZMod n))).raw B, u.Closed 0 ∧ u.Epic := by
  obtain ⟨Y,f,hf,sf,s,-,g⟩ := h.generator
  obtain ⟨v,c,m⟩ := cyclic (fun y => a (f y)) s (sec.ext (fun y => k _ _))
  have r := rawCocartLeft hf (constant Y (ZMod n))
  refine ⟨Y,f,hf,sf,_,r.closed_desc c,?_⟩
  refine Spans.iff.mp g (fun x => (r.desc v x).val.range) (fun y => ?_)
  exact ⟨_,(DFunLike.congr_fun (raw.ext_iff.mp (r.fac v) y) _).trans (m y)⟩

end BSD.Moon.Box

end
end OAI.NumberTheory.BirchSwinnertonDyer
