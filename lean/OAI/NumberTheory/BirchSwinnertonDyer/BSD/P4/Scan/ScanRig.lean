module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Scan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.Rel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift

/-!
# Testing lifts section by section
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open Filter _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Log

variable {α I : Type}
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable [Finite I] [LinearOrder I] {D : Dial b I T}


namespace Scan

variable {X X' X'' : Room R B D} {Y Y' Y'' : ∀ s : Sonde R b B, s.Room}
variable (S : Scan D X Y) (S' : Scan D X' Y') (S'' : Scan D X'' Y'')
variable {d e a c : T}


/-- Sensed section object. -/
abbrev shelf (D : Dial b I T) (Y : ∀ s : Sonde R b B, s.Room) (d : T) : Seen R b B :=
  fun s => (Γ (Y s)).obj (s.tw D d)

/-- Rig on sensed sections at any integral twist. -/
@[instance_reducible]
def rig (d : T) : Rig (saw R b B) (shelf D Y d) where
  rep := (Γ X).obj d
  iso :=
    { hom := fun s => ((S.test s).app d).hom
      inv := fun s => ((S.test s).app d).inv
      hom_inv_id := funext fun s => ((S.test s).app d).hom_inv_id
      inv_hom_id := funext fun s => ((S.test s).app d).inv_hom_id }

lemma represented_high : ∀ᶠ d in D.rays.high, (S.rig d).Represented :=
  S.pm.repr_high


lemma ap_eq_iff (f : (Γ X).obj d ⟶ (Γ X').obj e)
    (g : shelf D Y d ⟶ shelf D Y' e) :
    (S.rig d).ap (S'.rig e) f = g ↔
    ∀ s : Sonde R b B, (Obj.change s.change).map f ≫ ((S'.test s).app e).hom =
      ((S.test s).app d).hom ≫ g s := by
  rw [Rig.ap_eq_iff]
  exact funext_iff


def up (D : Dial b I T) (Y : ∀ s : Sonde R b B, s.Room) (h : d ≤ e) :
    shelf D Y d ⟶ shelf D Y e :=
  fun s => (Γ (Y s)).map (homOfLE ((s.tw D).monotone h))

lemma ap_up (h : d ≤ e) :
    (S.rig d).ap (S.rig e) ((Γ X).map (homOfLE h)) = up D Y h :=
  (S.ap_eq_iff _ _ _).mpr fun s => (S.test s).naturality h

lemma lift_up (h : d ≤ e) : (S.rig d).Lift (S.rig e) (up D Y h) :=
  ⟨_, S.ap_up h⟩

/-- Sensed ordinary arrow on sections. -/
def natApp (D : Dial b I T) (g : ∀ s, Y s ⟶ Y' s) (d : T) :
    shelf D Y d ⟶ shelf D Y' d :=
  fun s => (Γmap (g s)).app (s.tw D d)

lemma ap_nat {f : X ⟶ X'} {g : ∀ s, Y s ⟶ Y' s}
    (h : ∀ s, (S.test s).NatRel (S'.test s) f (g s)) (d : T) :
    (S.rig d).ap (S'.rig d) ((Γmap f).app d) = natApp D g d :=
  (S.ap_eq_iff _ _ _).mpr fun s => h s d


lemma lift_nat {f : X ⟶ X'} {g : ∀ s, Y s ⟶ Y' s}
    (h : ∀ s, (S.test s).NatRel (S'.test s) f (g s)) (d : T) :
    (S.rig d).Lift (S'.rig d) (natApp D g d) :=
  ⟨_, S.ap_nat S' h d⟩

/-- Family of sensed saturated arrows with fee bound. -/
structure Arrow (D : Dial b I T) (Y Y' : ∀ s : Sonde R b B, s.Room) (d : T) where
  cost (s : Sonde R b B) : STw s.p I
  val (s : Sonde R b B) : Sat (Y s) (Y' s) (cost s)
  fee (s : Sonde R b B) : Txn.Fee (s.tw D) (s.tw D) d (cost s)

variable (g : Arrow D Y Y' d)

def Arrow.app (a c : T) (h : a + d ≤ c) :
    shelf D Y a ⟶ shelf D Y' c :=
  fun s => (g.val s).Γ.app (s.tw D a) (s.tw D c) (g.fee s h)

omit [LinearOrder I] in
lemma Arrow.pre {a a' c : T} (k : a ≤ a') (h : a' + d ≤ c) :
    up D Y k ≫ g.app a' c h = g.app a c ((add_le_add_left k _).trans h) :=
  funext fun s => (g.val s).Γ.pre _ _

omit [LinearOrder I] in
lemma Arrow.post {a c c' : T} (h : a + d ≤ c) (k : c ≤ c') :
    g.app a c h ≫ up D Y' k = g.app a c' (h.trans k) :=
  funext fun s => (g.val s).Γ.post _ _

def Rel (f : Sat X X' d) (g : Arrow D Y Y' d) : Prop :=
  ∀ s, (S.test s).Rel (S'.test s) f (g.val s)


/-- Lifts to a saturated arrow. -/
def Lift (g : Arrow D Y Y' d) : Prop :=
  ∃ f, S.Rel S' f g

variable {S S' g} {f f' : Sat X X' d}

lemma Rel.ap (hf : S.Rel S' f g) (a c : T) (h : a + d ≤ c) :
    (S.rig a).ap (S'.rig c) (f.Γ.app a c h) = g.app a c h :=
  (S.ap_eq_iff S' _ _).mpr fun s => (hf s).comm ..

lemma Lift.app (hg : S.Lift S' g) (a c : T) (h : a + d ≤ c) :
    (S.rig a).Lift (S'.rig c) (g.app a c h) :=
  let ⟨_,hf⟩ := hg
  ⟨_, hf.ap a c h⟩

lemma rel_high (h : ∀ᶠ a in D.rays.high,
    (S.rig a).ap (S'.rig (a + d)) (f.Γ.app a _ le_rfl) = g.app a _ le_rfl) :
    S.Rel S' f g := by
  intro s
  apply Txn.rel_high (s.rays_tw D) (S'.pmSense s).toIsWeak (g.fee s)
  filter_upwards [h] with a ha using (S.ap_eq_iff S' _ _).mp ha s


variable (S S')

lemma ext_high (h : ∀ᶠ a in D.rays.high,
    (S.rig a).ap (S'.rig (a + d)) (f.Γ.app a _ le_rfl) =
      (S.rig a).ap (S'.rig (a + d)) (f'.Γ.app a _ le_rfl)) :
    f = f' := by
  apply Sat.ext_Γ_high S.pm.toIsSheaf S'.pm.toIsSheaf
  filter_upwards [h, S.represented_high,
    (D.rays.high_shift d).eventually S'.represented_high]
    with a ha hx hy using hx.ap_injective hy ha


variable {S S'}

lemma Rel.unique (h : S.Rel S' f g) (h' : S.Rel S' f' g) : f = f' :=
  S.ext_high S' (Eventually.of_forall fun _ => (h.ap ..).trans (h'.ap ..).symm)


variable (S S' g)

/-- Enough that each high section separately lift. -/
lemma lift_high (h : ∀ᶠ a in D.rays.high,
    (S.rig a).Lift (S'.rig (a + d)) (g.app a _ le_rfl)) :
    S.Lift S' g := by
  have p := h.and (S.represented_high.and
    ((D.rays.high_shift d).eventually S'.represented_high))
  obtain ⟨f,hf⟩ := S.pm.toIsSheaf.sat_lift_high S'.pm.toIsSheaf
    p (fun _ ha => ha.1.pick) (by
      intro a c ha hc k
      apply ha.2.1.ap_injective hc.2.2
      rw [Rig.ap_comp _ (S.rig c), Rig.ap_comp _ (S'.rig (a + d)),
        S.ap_up, S'.ap_up, Rig.Lift.ap_pick, Rig.Lift.ap_pick, g.pre, g.post])
  exact ⟨f, rel_high (p.mono fun a ha => by rw [hf a ha]; exact ha.1.ap_pick)⟩

lemma lift_iff : S.Lift S' g ↔ ∀ᶠ a in D.rays.high,
    (S.rig a).Lift (S'.rig (a + d)) (g.app a _ le_rfl) :=
  ⟨fun h => Eventually.of_forall fun _ => h.app .., S.lift_high S' g⟩


lemma ext_rel {u : ∀ s : Sonde R b B, STw s.p I} (g : ∀ s, Sat (Y s) (Y' s) (u s))
    (h : ∀ s, (S.test s).Rel (S'.test s) f (g s))
    (h' : ∀ s, (S.test s).Rel (S'.test s) f' (g s)) :
    f = f' :=
  Rel.unique (g := ⟨u, g, fun s => (h s).fee⟩) (S := S) (S' := S') h h'

lemma ext_natRel {i i' : X ⟶ X'} (g : ∀ s, Y s ⟶ Y' s)
    (h : ∀ s, (S.test s).NatRel (S'.test s) i (g s))
    (h' : ∀ s, (S.test s).NatRel (S'.test s) i' (g s)) :
    i = i' := by
  have := S.ext_rel S' _ (fun s => (h s).ofNat) (fun s => (h' s).ofNat)
  simpa using congrArg Sat.nat this

lemma lift_nat_high (g : ∀ s, Y s ⟶ Y' s)
    (h : ∀ᶠ a in D.rays.high, (S.rig a).Lift (S'.rig a) (natApp D g a)) :
    ∃ f, ∀ s, (S.test s).NatRel (S'.test s) f (g s) := by
  let u : Arrow D Y Y' 0 := ⟨0, fun s => .ofNat (g s), fun _ => .zero _⟩
  suffices S.Lift S' u from let ⟨f,hf⟩ := this; ⟨f.nat, fun s => by simpa [u] using (hf s).nat⟩

  apply S.lift_high
  filter_upwards [h] with a ha
  apply (ha.comp (S'.lift_up (by simp))).congr
  funext s
  exact (show (Γmap (g s)).app (s.tw D a) ≫ _ =
    (Sat.ofNat (g s)).Γ.app _ _ (u.fee s le_rfl) by rw [Sat.Γ_ofNat, Sat.ofNat_app]; rfl)

end Scan
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
