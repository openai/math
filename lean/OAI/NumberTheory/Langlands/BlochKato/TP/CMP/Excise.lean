module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Venue
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Stacks

/-!
# Excision when adding a puncture

For an additional place `v`, represent principal parts with `v`-entry
regular by interpolation. Then forget this entry to obtain the principal
parts at the smaller puncture set. Kernel: the disk at `v`. This yields
a short exact sequence for formal cochains at any common scene.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

noncomputable section
open DC Function Finset

open Album Album.Library
open scoped ENNReal Classical

namespace Curve.Fil.Good

variable {R : Type} [Ring R] {C : Curve R} {F : C.Fil}
variable {v : VPlace} {S : Finset VPlace}

local notation "T" => insert v S
local notation "q[" s "]" => C.mkP s (F.mer s)
abbrev first (v : VPlace) (S : Finset VPlace) : ↥(insert v S) := ⟨v, mem_insert_self ..⟩

local notation "new" => first v S

abbrev raise (v : VPlace) (w : ↥S) : ↥(insert v S) :=
  ⟨w, mem_insert_of_mem w.property⟩

private theorem defined (x : ∀ w : ↥T, C.L w)
    (hx : x new ∈ F.tail v 0) (hz : q[T] x = 0) :
    q[S] (fun w => x (raise v w)) = 0 := by
  obtain ⟨z,hz,e⟩ := mkP_zero.mp hz
  refine mkP_zero.mpr ⟨z, F.mem_mer.mpr fun w hw => ?_, fun w => e (raise v w)⟩
  by_cases h : w = v
  · subst w; exact (e new).symm ▸ hx
  exact F.mem_mer.mp hz w (by simp [h,hw])

variable (g : F.Good) (hs : S.Nonempty) (hv : v ∉ S)
include g hs hv

lemma represent (p : F.P T) :
    ∃ x, q[T] x = p ∧ x new ∈ F.tail v 0 := by
  obtain ⟨w, hw⟩ := hs
  obtain ⟨c,hc⟩ := g.rates
  let d := Finsupp.single w (-c)
  have here : Here T d := by
    intro z hz
    exact Finsupp.single_eq_of_ne (by rintro rfl; exact hz (mem_insert_of_mem hw))
  have hot := hc.hot d (by simp [d])
  obtain ⟨x,rfl⟩ := F.stack_surj rfl here hot p
  have e : d v = 0 := Finsupp.single_eq_of_ne (by rintro rfl; exact hv hw)
  exact ⟨fun i => x i, rfl, e ▸ (x new).property⟩

lemma exists_excise :
    ∃ f : F.P T →ₗ[R] F.P S, ∀ x, x new ∈ F.tail v 0 →
      f (q[T] x) = q[S] (fun w => x (raise v w)) := by
  choose x e he using g.represent hs hv
  let f p := q[S] (fun w => x p (raise v w))
  have hf (y) (hy : y new ∈ F.tail v 0) :
      f (q[T] y) = q[S] (fun w => y (raise v w)) := by
    apply eq_of_sub_eq_zero
    rw [show f _ = q[S] _ from rfl, ← map_sub]
    exact defined (x _ - y) (Submodule.sub_mem _ (he _) hy) (by rw [map_sub, e, sub_self])
  refine ⟨⟨⟨f, ?_⟩, ?_⟩, hf⟩
  · intro p q
    change _ = q[S] _ + q[S] _
    nth_rw 1 [← e p]
    nth_rw 1 [← e q]
    rw [← map_add, ← map_add]
    exact hf _ (Submodule.add_mem _ (he _) (he _))
  · intro r p
    change f _ = r • q[S] _
    nth_rw 1 [← e p]
    rw [← map_smul, ← map_smul]
    exact hf _ (Submodule.smul_mem _ _ (he _))

def excise := (g.exists_excise hs hv).choose

lemma excise_mk (x) (hx : x new ∈ F.tail v 0) :
    g.excise hs hv (q[T] x) = q[S] (fun w => x (raise v w)) :=
  (g.exists_excise hs hv).choose_spec x hx

omit g hs in
lemma raise_ne (w : ↥S) : raise v w ≠ new := by
  intro e
  exact hv ((show w.val = v from congrArg Subtype.val e) ▸ w.property)

lemma excise_light (w : ↥S) (x) :
    g.excise hs hv (F.light T (raise v w) x) = F.light S w x := by
  change g.excise _ _ (q[T] (Pi.single (raise v w) x)) = q[S] (Pi.single w x)
  rw [excise_mk]
  · congr 1
    funext i
    by_cases e : i = w
    · subst i; simp
    have e' : raise v i ≠ raise v w := fun h => e (Subtype.ext (congrArg (fun z : ↥T => z.val) h))
    simp [e,e']
  · simp [(raise_ne hv w).symm]

lemma excise_short :
    SES ((F.light T new).comp (F.tail v 0).subtype) (g.excise hs hv) := by
  constructor
  · have card : 2 ≤ (T).card := by
      rw [card_insert_of_notMem hv]
      exact Nat.add_le_add_right (card_pos.mpr hs) 1
    exact fun _ _ e => Subtype.ext (g.light_inj card new e)
  · intro p
    constructor
    · obtain ⟨x,rfl,hx⟩ := g.represent hs hv p
      rw [excise_mk _ _ _ _ hx, mkP_zero]
      rintro ⟨z,hz,e⟩
      have h := F.mem_mer.mp hz
      refine ⟨⟨x new - C.ev v z, Submodule.sub_mem _ hx (h _ hv)⟩, Eq.symm ?_⟩
      change _ = q[T] (Pi.single new (x new - C.ev v z))
      rw [← sub_eq_zero, ← map_sub, mkP_zero]
      refine ⟨z, F.mem_mer.mpr (fun i hi => h _ (fun k => hi (mem_insert_of_mem k))), ?_⟩
      rintro ⟨w,hw⟩
      rw [Pi.sub_apply]
      rcases mem_insert.mp hw with (r | m)
      · subst w
        rw [show (⟨v,hw⟩ : ↥T) = new from rfl, Pi.single_eq_same, sub_sub_cancel]
      · let i : ↥S := ⟨w,m⟩
        rw [Pi.single_eq_of_ne (show (⟨w,hw⟩ : ↥T) ≠ new from raise_ne hv i), sub_zero]
        exact e i
    · rintro ⟨x,rfl⟩
      change g.excise _ _ (q[T] (Pi.single new x.val)) = 0
      rw [excise_mk]
      · convert map_zero q[S] using 2
        funext i; exact Pi.single_eq_of_ne (raise_ne hv i) _
      · rw [Pi.single_eq_same]; exact x.property
  · intro p
    obtain ⟨y,rfl⟩ := mkP_surj p
    let x (i : ↥T) : C.L i := if h : i.val ∈ S then y ⟨_,h⟩ else 0
    refine ⟨q[T] x, ?_⟩
    rw [excise_mk]
    · congr 1; funext i; simp [x,raise]
    · simp [x,first,hv]

end Curve.Fil.Good

variable {S T : Finset VPlace} {h : ℝ}

lemma Scene.bigger (c : Scene S h) (i : S ⊆ T) : Scene T h :=
  ⟨c.pos, fun v => i (c.arch v), fun q h => c.avoids q (fun k => h (i k))⟩

abbrev Coat.bigger (A : Coat S) (i : S ⊆ T) : Coat T :=
  ⟨A.M, A.dye, ⟨A.good.toAction, fun q h => A.good.unram q (fun k => h (i k))⟩⟩

lemma Scene.plus (c : Scene S h) (v : VPlace) : Scene (insert v S) h :=
  c.bigger (subset_insert _ _)

abbrev Coat.plus (A : Coat S) (v : VPlace) : Coat (insert v S) :=
  A.bigger (subset_insert _ _)

namespace Venue

open Curve.Fil.Good

variable {E : Point} {W : Nominal E.R} {B : Album W}
variable (V : Venue B) (c : Scene S h) (A : Coat S)
variable {v : VPlace} (hv : v ∉ S)

def pourDisk : (V.disk c A hv).Hom (V.core (c.plus v) (A.plus v)) :=
  -- restriction of pay
  let p := V.lib.pay (c.plus v) (A.plus v).good (first v S)
  ⟨fun D => (p.app D).comp (Submodule.subtype _), fun r x => p.map_res r x.val⟩

@[no_expose] def yieldCore : (V.core (c.plus v) (A.plus v)).Hom (V.core c A) where
  app D := (V.lib.good A.M D.val.test).excise c.hasPlace hv
  map_res {D F} r p := by
    obtain ⟨x,rfl,hx⟩ := (V.lib.good A.M _).represent c.hasPlace hv p
    change Curve.Fil.Good.excise (V.lib.good A.M _) c.hasPlace hv (B.send _ _ r _) = B.send _ _ r _
    rw [V.lib.send_mk (c.plus v) (A.plus v).good D.property, excise_mk _ _ _ x hx,
      V.lib.send_mk c A.good D.property, excise_mk]
    exact V.lib.sw_disk c A.good hv D.property F.property r hx

abbrev drop : V.geo (c.plus v) (A.plus v) ⟶d V.geo c A :=
  (V.yieldCore c A hv).extendCx

lemma drop_short [SysAPI] :
    Short (V.pourDisk c A hv).extendCx (V.drop c A hv) :=
  Sys.extendCx_short (V.disk_palm c A hv) (V.palm _ _) (V.palm _ _) _ _
    (fun D => (V.lib.good A.M D.val.test).excise_short c.hasPlace hv)

lemma drop_pay (w : ↥S) (x) :
    (V.drop c A hv).f ((V.pay (c.plus v) (A.plus v) (raise v w)).f x) =
      (V.pay c A w).f x := by
  apply Sys.read_ext
  intro s _ D _
  rw [drop, Sys.read_extendCx, read_pay, read_pay]
  exact (V.lib.good A.M D.val.test).excise_light c.hasPlace hv w _

end Venue

end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
