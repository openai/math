module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Travel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Act
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Budget
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.MapsTo


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P3.Raw

open P4 P2 Rx

/-- Budget for the cost of separating leaf colors at level F. -/
def Tint (F : Level) (v : Place ℚ) (w : Spoke) (q : ℝ) : Prop :=
  ∀ (c : F.G) (u z : Spoke), u.Valid → z.Valid → u ≤ w → z ≤ w →
    (∀ g, F.res g ≠ c → u g = 0) →
    (∀ g, F.res g = c → z g = 0) →
    ∃ b : Place ℚ →₀ ℝ,
      b v ≤ q ∧ Guards (ofSeam u.profile) (ofSeam z.profile) (Pole.uniform b)


/-- A payout plan: travel over the spoke and then pay for tint. -/
def Payout (F : Level) (v : Place ℚ) (k l : ℝ) (w : Spoke) : Prop :=
  w.Valid → ∃ q d t : ℝ, Tint F v w q ∧ 0 ≤ d ∧ 0 ≤ t ∧
    ((d ≤ k ∧ l ≤ t - q ∧
        Guards (ofSeam w.profile.transpose) (ofX (t • Pole.atBase v)) (d • Pole.atBase v))
      ∨
     (-d ≤ k ∧ l ≤ -t - q ∧
        Guards (ofSeam w.profile) (ofX (d • Pole.atBase v)) (t • Pole.atBase v)))

open Subobject

section
variable {C : Context} (D : Sheet C) {v : Place ℚ} {a : Wheel C (.laur v)}
variable {M N : FAb} {F : Level} {i : ℝ}

open Classical

private def dyed (a : Wheel C (.laur v)) (i : ℝ) (s : Set F.G) : Wheel C (.laur v) :=
  ⟨a.val.setWind i (fun g => if F.res g ∈ s then a.val.wind i g else 0),
   a.property.valid.setWind _
    ((Node.Hue.laur (fun T => (isOpen_discrete T).preimage F.continuous_res)).zip (a.property.hue i)
      (fun c w => if c ∈ s then w else 0))⟩

private lemma wind_dyed (s : Set F.G) (g) :
    (dyed a i s).val.wind i g =
      if F.res g ∈ s then a.val.wind i g else 0 := by
  simp [dyed]

private lemma dyed_refill (h : a.val.Leaf i) (s : Set F.G) :
    Refill i a.val (dyed a i s).val :=
  ⟨h,rfl,rfl,fun _ _ n => (a.val.setWind_wind_of_ne n _).symm⟩

private lemma dyed_burst (h : a.val.Leaf i) (s : Set F.G) :
    Burst i a.val (dyed a i s).val (dyed a i sᶜ).val := by
  refine ⟨dyed_refill h _, dyed_refill h _, ?_, ?_⟩ <;>
    intro g t <;> by_cases p : F.res g ∈ s <;> simp [wind_dyed,p]

private lemma dyed_le (s : Set F.G) :
    (dyed a i s).val.wind i ≤ a.val.wind i := by
  intro g; rw [wind_dyed]
  split
  · exact le_rfl
  · exact Stars.Window.zero_le _

private abbrev dye (F : Level) (i : ℝ) (a : Spokes) (x : Paint) :=
  F.res (x i * (x a.root)⁻¹)

private lemma dye_label (h : a.val.Leaf i) (F : Level) :
    (Node.laur v).Label a.val.face (dye F i a.val) :=
  (Node.Hue.laur (fun T => (isOpen_discrete T).preimage F.continuous_res)).relative
    h.1 a.val.root_mem

private lemma good_dyed (h : a.val.Leaf i) (s : Set F.G) {x}
    (hx : Good (dyed a i s).val x) : dye F i a.val x ∈ s := by
  have p : (dyed a i s).val.wind i (x i * (x a.val.root)⁻¹) ≠ 0 := hx i h
  rw [wind_dyed] at p
  exact of_not_not (fun n => p (ite_eq_right n))

private lemma move_dyed (h : a.val.Leaf i) {s : Set F.G} {φ : F.G → (M ⟶ N)}
    (eq : ∃ z, ∀ c ∈ s, φ c = z) (d : ℝ) :
    MapsTo (D.act a (φ ∘ dye F i a.val)) (D.depth a M d)
      ((D.depth (dyed a i s) N d).pull
        ((move (le_refl D) le_rfl (dyed_burst h s).le_left).app N)) := by
  obtain ⟨z,hz⟩ := eq
  have l : (Node.laur v).Label a.val.face (φ ∘ dye F i a.val) := (dye_label h F).map φ
  rw [← MapsTo.comp_pull, Sheet.act_move _ _ _ l]
  have e := D.act_ext (dyed a i s) l (.const z) (fun x hx => hz _ (good_dyed h s hx))
  rw [e, Sheet.act_const]
  exact (mapsTo_iff_le_pull.mpr (depth_same _ (dyed_burst h s).le_left rfl M le_rfl)).comp
    (mapsTo_iff_le_pull.mpr (D.depth_coeff _ z d))

private lemma Tint.single (hi : a.val.Leaf i) {q}
    (h : Tint F v (a.val.spoke i) q)
    (c : F.G) (φ : F.G → (M ⟶ N)) (hz : ∀ g, g ≠ c → φ g = 0) (d : ℝ) :
    MapsTo (D.act a (φ ∘ dye F i a.val)) (D.depth a M d) (D.depth a N (d-q)) := by
  let s : Set F.G := {c}
  obtain ⟨g,le,hg⟩ := h c _ _
    ((dyed a i s).valid.spoke i) ((dyed a i sᶜ).valid.spoke i)
    (dyed_le _) (dyed_le _)
    (fun k hk => (wind_dyed _ _).trans (ite_eq_right hk))
    (fun k hk => (wind_dyed _ _).trans (ite_eq_right (not_not.mpr hk)))
  refine MapsTo.mono_right ?_
    (((dyed_burst hi s).depth_move D N hg d).trans
      (D.depth_antitone _ _ (by linarith)))
  rw [MapsTo.inf_right_iff]
  exact ⟨move_dyed D hi ⟨φ c, fun g e => congrArg φ e⟩ d,
    move_dyed D hi ⟨0,hz⟩ d⟩

lemma Tint.maps (hi : a.val.Leaf i) {q}
    (h : Tint F v (a.val.spoke i) q)
    (φ : F.G → (M ⟶ N)) (d : ℝ) :
    MapsTo (D.act a (fun x => φ (F.res (x i * (x a.val.root)⁻¹)))) (D.depth a M d)
      (D.depth a N (d-q)) := by
  suffices ∀ s : Finset F.G, ∀ f : F.G → (M ⟶ N), (∀ g, g ∉ s → f g = 0) →
      MapsTo (D.act a (f ∘ dye F i a.val)) (D.depth a M d) (D.depth a N (d-q)) by
    exact this Finset.univ φ (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro f hz
    exact h.single D hi 1 f (fun g _ => hz g (Finset.notMem_empty _)) d
  | @insert c s _ ih =>
    intro f hz
    let l (g) := if g = c then f g else 0
    let r (g) := if g = c then 0 else f g
    have e (g) : f g = l g + r g := by by_cases n : g = c <;> simp [l,r,n]
    rw [show f ∘ dye F i a.val = fun x => l (dye F i a.val x) + r (dye F i a.val x)
        from funext fun x => e _,
      D.act_add _ ((dye_label hi F).map _) ((dye_label hi F).map _)]
    refine (h.single D hi c l (fun g n => ite_eq_right n) d).add (ih r (fun g n => ?_))
    dsimp [r]
    split
    · rfl
    exact hz g (by simpa [n])

lemma Payout.travel (β : Stable.Budget G)
    (pays : ∀ k l w, β.cross k l w → Payout F v k l w)
    {b : Wheel C (.laur v)} (s : a.val ≤ b.val) (φ : F.G → (M ⟶ N)) {k l : ℝ}
    (hc : β.Covers a.val b.val k l) :
    MapsTo ((move (le_refl D) le_rfl s).app M ≫
        D.act b (fun x => φ (F.res (x a.val.root * (x b.val.root)⁻¹))))
      (D.depth a M k) (D.depth b N l) := by
  by_cases eq : a.val.root = b.val.root
  · simp only [eq, mul_inv_cancel, map_one, Sheet.act_const]
    exact (mapsTo_iff_le_pull.mpr (depth_same _ s eq M (hc.same eq))).comp
      (mapsTo_iff_le_pull.mpr (D.depth_coeff _ _ l))
  have leaf : b.val.Leaf a.val.root := ⟨s.1 a.val.root_mem,eq⟩
  obtain ⟨q,d,t,tint,hd,ht,o⟩ := pays _ _ _ (hc.diff eq) (b.valid.spoke a.val.root)
  have pass := Pass.ofWheel (le_refl D) s
  suffices ∃ r, l ≤ r-q ∧ ((D.shift D a.val b.val M).localMap v).Allows k r by
    obtain ⟨r,le,h⟩ := this
    exact (mapsTo_iff_le_pull.mpr (depth_move le_rfl s M _ _ h)).comp
      ((tint.maps D leaf φ r).mono_right (D.depth_antitone _ _ le))
  rcases o with ⟨le,e,g⟩|⟨le,e,g⟩
  · exact ⟨_,e,(pass.allows_depth M eq hd ht g).mono le le_rfl⟩
  · exact ⟨_,e,(pass.allows_pole M eq hd ht g).mono le le_rfl⟩

end

end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
