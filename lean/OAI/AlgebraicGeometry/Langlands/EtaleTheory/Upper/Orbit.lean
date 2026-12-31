module
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.PowerH

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Plane
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Scene
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.KStep
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ClockGF

/-! Scene of an affine open curve over the Disk.
Also: centrality of Frobenius in the Loop group of a finite field. -/

set_option autoImplicit false

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper

open CategoryTheory NumberTheory.Langlands.AG Space Site Function

variable (s : Disk)

namespace Disk


private lemma central_inverse {X : Spc} {x : etale.Pt X} (a : Loop x)
    (f : X ⟶ X) (hf : f = 𝟙 X)
    (r : Pt.Step x (x.map f)) (g : Pt.Step x x)
    (he : g.σ ≫ r.σ = 𝟙 _)
    (h : ∀ F : Sh etale X, ∃ b : F.Hom (F.pull f), b.pt x = F.step r) :
    Commute a g.journey := by
  subst f
  change Pt.Step x x at r
  have c : Commute a r.journey := by
    apply Journey.ext
    intro F hF y
    obtain ⟨b,hb⟩ := h F
    simp only [Journey.mul_map, AddEquiv.trans_apply, Pt.Step.journey_map]
    have n := a.natural hF hF b y
    erw [hb] at n; exact n
  have e : g.journey = r.journey⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    have k : r.trans g = .refl x := Pt.Step.ext he
    simpa only [Pt.Step.journey_trans, Pt.Step.journey_refl] using!
      congrArg Pt.Step.journey k
  rw [e]; exact c.inv_right

private lemma pow_spec {A : Type} [CommRing A] (h : InChar s.p (spec A)) :
    h.power s.d = sp (InChar.ringPow (inChar_spec.mp h) s.d) :=
  h.power_spec s.d

public lemma central (a : Loop (geoPt s.x)) :
    Commute a s.x_fixed.step.journey := by
  have h : InChar s.p s.base := inChar_spec.mpr (CharP.cast_eq_zero s.k s.p)
  refine central_inverse a (h.power s.d) ?_ (h.step s.d _) _ ?_
    (fun F => ⟨F.power h s.d, F.power_pt ..⟩)
  · rw [pow_spec, ← sp_id]
    exact congrArg sp (RingHom.ext fun b => Subtype.ext ((memGF' ..).mp b.property))
  · change spGF s.Ω s.p s.d ≫ (h.pull s.x).power s.d = 𝟙 _
    rw [pow_spec, spGF, ← sp_comp, ← sp_id]
    apply congrArg sp
    exact RingHom.ext (fun b =>
      (map_pow (gFrob ..) b _).trans (gFrob_apply_pow ..))


end Disk

section
variable {X : Spc} {p q : etale.Pt X}

public def there (a : Journey p q) : Loop q →* Loop p where
  toFun g := a.trans (g.trans a.symm)
  map_one' := by
    ext
    simp
  map_mul' _ _ := by
    ext
    simp

public lemma there_spec (a : Journey p q) (g : Loop q) :
    (there a g).trans a = a.trans g := by
  change (a.trans (g.trans a.symm)).trans _ = _
  ext
  simp

private lemma conj_there (a : Journey p q) (g : Loop q) (h : Loop p)
    (e : IsConj h (there a g)) :
    ∃ b : Journey p q, h = there b g := by
  obtain ⟨t,rfl⟩ := isConj_iff.mp e.symm
  refine ⟨t⁻¹.trans a, ?_⟩
  change t * (a.trans (g.trans a.symm)) * _ = (_ : Journey p q).trans (g.trans _)
  ext
  simp

end

section
variable {X : Spc} {Ω : Type} [Field Ω] [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p]
  {x : spec Ω ⟶ X} {n : ℕ}

private lemma stepPow (hx : GFFixed p n x) (m : ℕ) :
    hx.step.journey ^ m = (hx.mul m).step.journey := by
  induction m with
  | zero =>
    rw [pow_zero]
    simp [GFFixed.step_zero]
    rfl
  | succ m ih =>
    rw [pow_succ, ih]
    simpa only [Nat.mul_succ, Pt.Step.journey_trans] using!
      congrArg Pt.Step.journey ((hx.mul m).step_add hx).symm

end

namespace Disk

private lemma reroute {X : Spc} {r p : etale.Pt X} (a : Journey r p)
    {g : Loop r} {c : Loop p} (b : Journey r p) (hc : ∀ d, Commute d c)
    (ha : g.trans a = a.trans c) : g.trans b = b.trans c := by
  let d := a.symm.trans b
  have e : a.trans d = b := by ext; simp [d]
  rw [← e]
  exact (congrArg (·.trans d) ha).trans (congrArg a.trans (hc d).eq)

private lemma shuttle {r : etale.Pt s.base} (n)
    {y : spec s.Ω ⟶ s.base} (e : y = s.x) (hy : GFFixed s.p (s.d*n) y)
    (a : Journey r (geoPt y)) (g : Loop r) (b : Journey r (geoPt s.x))
    (ha : g.trans a = a.trans hy.step.journey) :
    g.trans b = b.trans (s.x_fixed.step.journey ^ n) := by
  subst y
  exact reroute a b (fun d => (s.central d).pow_right n) (by rw [stepPow]; exact ha)

public lemma relay {X : Spc} {y : spec s.Ω ⟶ X} {p : etale.Pt X} (n)
    (hy : GFFixed s.p (s.d*n) y) {f : X ⟶ s.base} (e : y ≫ f = s.x)
    (a : Journey p (geoPt y)) (b : Journey (p.map f) (geoPt s.x)) :
    ((there a hy.step.journey).push f).trans b = b.trans (s.x_fixed.step.journey ^ n) := by
  refine s.shuttle n e (hy.comp f) (a.push f) _ b ?_
  have h := congrArg (·.push f) (there_spec a hy.step.journey)
  exact h.trans (congrArg (a.push f).trans (Pt.Step.map_journey hy.step f).symm)

end Disk

variable {X : Spc}

/-- Based itinerary through all rational points (in the affine chart). -/
public structure Orbit (j : X ⟶ s.line) (p : etale.Pt X) where
  mono : Mono j
  y (a : s.Ω) (h : spot (s.z a) ∈ Set.range (ptMap j)) : spec s.Ω ⟶ X
  path (a h) : Journey p (geoPt (y a h))
  fac (a h) : y a h ≫ j = s.z a

namespace Orbit

variable {s} {j : X ⟶ s.line} {p : etale.Pt X} (o : Orbit s j p)

public lemma obtain_orbit (hp : etale.PathBase X) [mono : Mono j] (hj : Immersion j) :
    Nonempty (Orbit s j p) := by
  choose y hy using fun a h => (spot_lift hj (s.z a)).mp h
  exact ⟨mono, y, fun _ _ => (hp.journey ..).some, hy⟩

open Classical in
public def points (j : X ⟶ s.line) (n : ℕ+) : Finset (s.E n) :=
  Finset.univ.filter fun u => spot (s.z u) ∈ Set.range (ptMap j)

public lemma mem {n : ℕ+} (u : s.E n) :
    u ∈ points j n ↔ spot (s.z u) ∈ Set.range (ptMap j) := by
  classical
  simp [points]

public lemma fixed {n : ℕ+} (u : s.E n) (h) :
    GFFixed s.p (s.d*n) (o.y u h) := by
  have := o.mono
  apply GFFixed.of_comp j
  rw [o.fac]
  exact s.z_fixed u

open Classical in
public def letter {n : ℕ+} (u : s.E n) : Loop p :=
  if h : spot (s.z u) ∈ Set.range (ptMap j) then
    there (o.path u h) (o.fixed u h).step.journey
  else 1

public lemma letter_eq {n : ℕ+} (u : s.E n) (h) :
    o.letter u = there (o.path u h) (o.fixed u h).step.journey := by
  simp only [letter, h, ↓reduceDIte]

private def string (n : ℕ) : Multiset (Loop p) :=
  if hn : 0 < n then (points j ⟨n,hn⟩).val.map o.letter else 0

private lemma string_val (n : ℕ+) :
    o.string n = (points j n).val.map o.letter := by
  simp [string, n.pos]
  rfl

private lemma power (n m : ℕ+) (g : Loop p) (hg : g ∈ o.string n) :
    g ^ m.val ∈ o.string (n*m : ℕ+) := by
  rw [string_val, Multiset.mem_map] at hg ⊢
  obtain ⟨u,hu,rfl⟩ := hg
  have h := (mem _).mp (show u ∈ points j n from hu)
  refine ⟨s.raise n m u,(mem _).mpr h,?_⟩
  rw [letter_eq _ u h, ← map_pow, stepPow, letter_eq _ (s.raise n m u) h]
  simp only [PNat.mul_coe, ← Nat.mul_assoc]
  rfl

public def scene : Scene (Loop p) where
  q := s.q
  pos := s.qpos
  obs := o.string
  card n hn := by
    let k : ℕ+ := ⟨n, hn⟩
    change ((o.string k).card : ℝ) ≤ s.q ^ k.val
    rw [o.string_val k, Multiset.card_map, ← s.cardEq k]
    exact_mod_cast (points j k).card_le_univ
  powers _ _ hn hm g hg := ⟨_,o.power ⟨_,hn⟩ ⟨_,hm⟩ g hg,IsConj.refl _⟩

public lemma rate : o.scene.q = s.q := by unfold scene; rfl

public lemma observations (n : ℕ+) :
    o.scene.obs n = (points j n).val.map o.letter :=
  o.string_val n

/-- Marked Frobenius (including conjugates!) always comes from a path. -/
public lemma marked (m : o.scene.Mark) :
    ∃ (y : spec s.Ω ⟶ X) (a : Journey p (geoPt y)) (hy : GFFixed s.p (s.d*m.n) y),
      y ≫ j ≫ s.proj = s.x ∧ m.g = there a hy.step.journey := by
  obtain ⟨g,hg,e⟩ := m.conjugate
  change g ∈ o.scene.obs (⟨m.n,m.pos⟩ : ℕ+).val at hg
  erw [o.observations ⟨m.n,m.pos⟩, Multiset.mem_map] at hg
  obtain ⟨u,hu,rfl⟩ := hg
  have h := (mem _).mp (show u ∈ points j _ from hu)
  rw [o.letter_eq u h] at e
  obtain ⟨a,ha⟩ := conj_there _ _ _ e
  exact ⟨_,a,o.fixed u h, by rw [← Category.assoc, o.fac, s.z_proj], ha⟩

end Orbit
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper

