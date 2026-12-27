module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound.Ocean
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Blend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Blink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Dissolve

/-!
# Factoring the polynomial action through the shifted pin
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits

namespace BSD.P4.Etui
open Pin SharedCat

section
variable {A B : Type*} [Category* A] [Preadditive A] [Category* B] [Preadditive B]
variable (F : A ⥤ B) [F.Additive] {E N L : A}
variable (s : Spool E N L)

omit [Preadditive A] [Preadditive B] [F.Additive] in
/-- Pointwise lift through a split surjection in the arithmetic category. -/
lemma through {X Y : A} {f : X ⟶ Y} (h : Spans f) {Z} (u : Z ⟶ F.obj Y) :
    ∃ g, g ≫ F.map f = u := by
  obtain ⟨b,hb⟩ := h
  exact ⟨u ≫ F.map b, by rw [assoc,← F.map_comp,hb,F.map_id,comp_id]⟩

variable {U : End (F.obj s.P)} {V : End (F.obj N)}
variable (leg : U ≫ F.map s.leg = 0)
variable (band : U ≫ F.map s.band = F.map s.band ≫ V)
include leg band

lemma across :
    ∃ t : F.obj N ⟶ F.obj s.S,
      t ≫ F.map s.tucked ≫ F.map s.band = V := by
  obtain ⟨a,b,h⟩ := s.tail
  have e := congrArg F.map h
  rw [F.map_add,F.map_comp,F.map_comp,F.map_id] at e
  have k := congrArg (U ≫ ·) e
  rw [Preadditive.comp_add,comp_id,← assoc _ _ (F.map b),leg,zero_comp,add_zero] at k
  obtain ⟨q,hq⟩ := through F s.loose (𝟙 _)
  refine ⟨q ≫ U ≫ F.map a,?_⟩
  rw [assoc,← assoc _ _ (F.map s.band),assoc _ _ (F.map s.tucked),k,band,← assoc,hq,id_comp]

lemma by_sections :
    ∃ g : F.obj N ⟶ F.obj s.M,
      g ≫ F.map (s.mult ≫ s.stamp ≫ s.band) = V := by
  obtain ⟨t,ht⟩ := across F s leg band
  obtain ⟨g,hg⟩ := through F s.covers t
  refine ⟨g, ?_⟩
  rw [← assoc,s.comm,assoc,F.map_comp,← assoc,hg,F.map_comp,ht]

end

open Log Sound P2 LegTwist
variable {C : Context} {W : WX C} {i : W.α} {p : Nat.Primes}
variable {x : W.I} {a : Beat W.I p} {X : Raw C.R.A}
variable (r : Album W i p a X)

abbrev pile (C : Context) (p : Nat.Primes) := (powerEval C.R p).flip

def overMist (m : ∀ n, (mic W i p n).Moored a.cuts x) (v : Mist p) :
    End ((pile C p).obj X) where
  app n := (r.tape _).radioMist (m n.unop) v
  naturality n k u := by
    refine (r.says_reduce r u ((r.tape n.unop).says_run ..)
      ((r.tape k.unop).says_run ..) ?_).symm
    exact (r.tie n.unop k.unop).square_tints (r.tie n.unop k.unop) _ (m _) (m _) .brume .brume _

variable {w : Wrd W.I} {ps qs : List (Cut (STw p W.I))} {z : STw p W.I}
variable {r : Album W i p ⟨w, ps, z⟩ X}
variable {Y : Raw C.R.A} {t : Album W i p ⟨w, qs, z⟩ Y}

lemma over_square (m : ∀ n, (mic W i p n).Moored ps x)
    (k : ∀ n, (mic W i p n).Moored qs x)
    {f : X ⟶ Y} (recites : ∀ n, (r.tape n).Recites (t.tape n) ((channel C p n).map f))
    (v : Mist p) :
    overMist r m v ≫ (pile C p).map f = (pile C p).map f ≫ overMist t k v := by
  refine NatTrans.ext (funext fun ⟨n⟩ => ?_)
  have e := recites n
  exact (((r.tape n).says_run ..).comp e.says).unique
    (e.says.comp ((t.tape n).says_run ..))
    (e.step.write_brume e.word e.restr (m n) (k n) rfl (Brume.ofMist _ v))

variable {lo hi : ℝ} {τ q : ℕ} {le : lo ≤ hi}

lemma over_zero (r : Album W i p ⟨w, ps, z⟩ X)
    (k : ∀ n, (mic W i p n).Killed ps (legCut x (τ • Leg.strip le)))
    (h : Vapor.Inside p lo hi q) :
    overMist r (fun n => (k n).moored_leg) (ladder p q ^ τ) = 0 := by
  refine NatTrans.ext (funext fun ⟨n⟩ => ?_)
  exact ((r.tape n).says_run ..).zero
    (NatTrans.congr_app ((mic W i p n).brume_ladder (k n) w h) _)

private local instance : (pile C p).Additive where
  map_add := fun {_ _} _ _ => NatTrans.ext (funext fun n => ((powerEval C.R p).obj n).map_add)

variable {E N L : Raw C.R.A} {s : Spool E N L} {j k : Cut (STw p W.I)}
variable {d : Album W i p ⟨w, j :: ps, z⟩ L} {b : Album W i p ⟨w, k :: ps, z⟩ N}

lemma reach (u : Show d b s)
    (kill : ∀ n, (mic W i p n).Killed (j :: ps) (legCut x (τ • Leg.strip le)))
    (m : ∀ n, (mic W i p n).Moored (k :: ps) x)
    (h : Vapor.Inside p lo hi q) :
    ∃ g, g ≫ (pile C p).map (s.mult ≫ s.stamp ≫ s.band) =
      overMist b m (ladder p q ^ τ) := by
  have a := fun n => (kill n).moored_leg
  have c := fun n => (a n).overlay (m n)
  refine by_sections _ s ?_ (over_square c m u.band _)
  rw [over_square c a u.leg, over_zero d kill h]
  exact comp_zero

end BSD.P4.Etui

end OAI.NumberTheory.BirchSwinnertonDyer
