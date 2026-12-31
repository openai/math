module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WireEmbedding
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Relocate

/-! Canonical action of wire injections on locally supported elements. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WireEmbedding

open scoped Pointwise

variable {X Y : Type*} [MulAction Sym X] [MulAction Sym Y]
  (e f : WireEmbedding) {x : X} {y : Y} {s : Set Wire}

theorem exists_sym (hs : Local s) :
    ∃ g : Sym, ∀ w ∈ s, g • w = e w :=
  hs.extendOn e e.injective.injOn (by simp)

/-- Rewire a locally supported element (arbitrary value off that domain). -/
def act (x : X) : X :=
  haveI : Nonempty X := ⟨x⟩
  Classical.epsilon fun y =>
    ∀ s, Local s → Supports s x → ∀ g : Sym, (∀ w ∈ s, g • w = e w) → y = g • x

theorem act_eq (hs : Local s) (hx : Supports s x) {g : Sym}
    (hg : ∀ w ∈ s, g • w = e w) :
    e.act x = g • x := by
  suffices h : ∃ y, ∀ t, Local t → Supports t x →
      ∀ k : Sym, (∀ w ∈ t, k • w = e w) → y = k • x from
    Classical.epsilon_spec h s hs hx g hg
  refine ⟨g • x, ?_⟩
  intro t ht hx' g' hg'
  exact (hx.inter hx' hs ht).smul_eq fun w hw => (hg w hw.1).trans (hg' w hw.2).symm

theorem exists_act_eq (hx : Supported x) :
    ∃ g : Sym, e.act x = g • x := by
  obtain ⟨s,hs,hx⟩ := hx
  obtain ⟨g,hg⟩ := e.exists_sym hs
  exact ⟨g,e.act_eq hs hx hg⟩

theorem supported_act (hx : Supported x) : Supported (e.act x) := by
  obtain ⟨g,hg⟩ := e.exists_act_eq hx
  rw [hg]
  exact hx.smul g

theorem act_map (hx : Supported x) (m : X → Y)
    (hm : ∀ g : Sym, m (g • x) = g • m x) :
    e.act (m x) = m (e.act x) := by
  obtain ⟨s,hs,hx⟩ := hx
  obtain ⟨g,hg⟩ := e.exists_sym hs
  rw [e.act_eq hs hx hg, e.act_eq hs (hx.map m hm) hg, hm]

theorem act_prod (hx : Supported x) (hy : Supported y) :
    e.act (x,y) = (e.act x, e.act y) :=
  Prod.ext
    (e.act_map (hx.prod hy) Prod.fst (fun _ => rfl)).symm
    (e.act_map (hx.prod hy) Prod.snd (fun _ => rfl)).symm

theorem exists_act_eq_pair (hx : Supported x) (hy : Supported y) :
    ∃ g : Sym, e.act x = g • x ∧ e.act y = g • y := by
  obtain ⟨g,hg⟩ := e.exists_act_eq (hx.prod hy)
  exact ⟨g, by simpa [e.act_prod hx hy] using hg⟩

theorem apart_act (hx : Supported x) (hy : Supported y) :
    Apart (e.act x) (e.act y) ↔ Apart x y := by
  obtain ⟨g,hx,hy⟩ := e.exists_act_eq_pair hx hy
  rw [hx,hy,apart_smul]

theorem act_inj {x' : X} (hx : Supported x) (hx' : Supported x') :
    e.act x = e.act x' ↔ x = x' := by
  obtain ⟨g,hx,hx'⟩ := e.exists_act_eq_pair hx hx'
  rw [hx,hx']
  exact ⟨smul_left_cancel g, congrArg _⟩


@[simp] theorem act_wire (w : Wire) : e.act w = e w := by
  obtain ⟨g,hg⟩ := e.exists_sym (.singleton w)
  rw [e.act_eq (.singleton w) (supports_wire w) hg, hg _ rfl]

theorem act_set (hs : Local s) : e.act s = e '' s := by
  obtain ⟨g,hg⟩ := e.exists_sym hs
  rw [e.act_eq hs (supports_self s) hg]
  exact Set.image_congr hg

theorem supports_act_iff (hs : Local s) (hx : Supported x) :
    Supports (e '' s) (e.act x) ↔ Supports s x := by
  obtain ⟨g,hg,hg'⟩ := e.exists_act_eq_pair hs.supported hx
  rw [← e.act_set hs, hg,hg', supports_smul]

theorem supports_act (hs : Local s) (hx : Supports s x) :
    Supports (e '' s) (e.act x) :=
  (e.supports_act_iff hs (hx.supported hs)).mpr hx

theorem ofSym_act (g : Sym) (hx : Supported x) :
    (ofSym g).act x = g • x := by
  obtain ⟨s,hs,hx⟩ := hx
  exact act_eq _ hs hx (fun _ _ => rfl)

theorem one_act (hx : Supported x) :
    (1 : WireEmbedding).act x = x := (ofSym_act 1 hx).trans (one_smul _ _)


theorem mul_act (hx : Supported x) :
    (e * f).act x = e.act (f.act x) := by
  obtain ⟨s,hs,hx⟩ := hx
  obtain ⟨h,hh⟩ := f.exists_sym hs
  obtain ⟨g,hg⟩ := e.exists_sym (hs.image f)
  rw [e.act_eq (hs.image f) (f.supports_act hs hx) hg,
    f.act_eq hs hx hh, ← mul_smul]
  exact act_eq _ hs hx fun w hw => by rw [mul_smul, hh w hw, hg _ ⟨w,hw,rfl⟩]; rfl

theorem act_smul (g : Sym) (hx : Supported x) :
    e.act (g • x) = e.mapSym g • e.act x := by
  have he : e * ofSym g = ofSym (e.mapSym g) * e :=
    WireEmbedding.ext fun w => (mapSym_smul_apply e g w).symm
  rw [← ofSym_act g hx, ← e.mul_act _ hx, he, mul_act _ _ hx,
    ofSym_act _ (e.supported_act hx)]


/-- Lift an element supported on the range. -/
theorem exists_act (hs : Local s) (hx : Supports (e '' s) x) :
    ∃ x', Supports s x' ∧ e.act x' = x := by
  obtain ⟨g,hg⟩ := e.exists_sym hs
  have h : Supports s (g⁻¹ • x) := by
    have he : g • s = e '' s := Set.image_congr hg
    rw [← he] at hx
    simpa using hx.smul g⁻¹
  exact ⟨_, h, by rw [e.act_eq hs h hg, smul_inv_smul]⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WireEmbedding
