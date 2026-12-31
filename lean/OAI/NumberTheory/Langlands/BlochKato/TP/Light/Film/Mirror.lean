module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Echo
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Film.LightUp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Draws

/-!
# Light: transport along isomorphic active rectangles

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light


namespace Film

open Studio.RR

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
  {D : Type} [AddCommGroup D]
  {B : Type} [AddCommGroup B] [Module E.R B] {D' : Type} [AddCommGroup D']

def along (p : Film K E A D) (d : D) (c : Bool → Pole K) :=
  p.w (d + p.cut c)

/-- Rectangles mapped along all active shifts. -/
def Prints (p : Film K E A D) (d : D) (q : Film K E B D') (e : D') (f : A → B) : Prop :=
  Draws (p.along d) (q.along e) f

/-- Isomorphism on each stage. -/
def Mirrors (p : Film K E A D) (d : D) (q : Film K E B D') (e : D') (f : A → B) : Prop :=
  DrawsIso (p.along d) (q.along e) f

variable {p : Film K E A D} {d : D} {q : Film K E B D'} {e : D'} {f : A → B}

lemma Lit.along_mono (l : p.Lit R) (d) : Monotone (p.along d) := by
  intro a b ab
  obtain ⟨c,h,rfl⟩ := exists_nonneg_add_of_le ab
  rw [along, along, cut_add, ← add_assoc]
  exact l.grow h _

section
variable (l : p.Lit R) (l' : q.Lit R) (m : p.Prints d q e f)
include l m


private def pre (l : p.Lit R) (m : p.Prints d q e f) :
    Submodule E.R B →o Submodule E.R A where
  toFun y := {
    carrier := {x | (∃ c, x ∈ p.along d c) ∧ f x ∈ y}
    zero_mem' := ⟨⟨0, zero_mem _⟩, by rw [(m 0).zero]; exact zero_mem _⟩
    add_mem' := by
      rintro x z ⟨⟨a,ha⟩,h⟩ ⟨⟨b,hb⟩,g⟩
      obtain ⟨c,ca,cb⟩ := (l.along_mono d).directed_le a b
      refine ⟨⟨c, add_mem (ca ha) (cb hb)⟩, ?_⟩
      rw [(m c).add (ca ha) (cb hb)]
      exact add_mem h g
    smul_mem' := by
      rintro r x ⟨⟨a,ha⟩,h⟩
      refine ⟨⟨a,Submodule.smul_mem _ _ ha⟩,?_⟩
      rw [(m a).smul r ha]
      exact y.smul_mem _ h }
  monotone' := fun _ _ h _ hx => ⟨hx.1,h hx.2⟩

private theorem into (c) :
    p.w (d + p.cut c) ≤ pre l m (q.w (e + q.cut c)) :=
  fun _ hx => ⟨⟨c,hx⟩,(m c).mem hx⟩

include l'

private theorem expose {F} (g : Gentle F) (c) :
    p.z F (d + p.cut c) ≤ pre l m (q.z F (e + q.cut c)) := by
  intro x hx
  refine ⟨⟨c,l.z_le g _ hx⟩, ?_⟩
  rw [← Submodule.span_singleton_le_iff_mem,l'.read g]
  simp only [Submodule.span_singleton_le_iff_mem]
  refine ⟨(m c).mem (l.z_le g _ hx),fun a b t => ?_⟩
  have i := into l m (c + Pi.single false (-a))
  have j := into l m (c + Pi.single true (-b))
  simp only [cut_add,cut_x,cut_y,map_neg, ← add_sub_assoc, ← sub_eq_add_neg] at i j
  have cap := sup_le (i.trans ((pre l m).monotone le_sup_left))
    (j.trans ((pre l m).monotone le_sup_right))
  exact (cap (((l.read g _ _).mp le_rfl).2 _ _ t hx)).2

theorem prints_z {F} (g : Gentle F) {x} (hx : x ∈ p.z F d) :
    f x ∈ q.z F e := by
  have k := expose l l' m g 0
  simp only [cut_zero,add_zero] at k
  exact (k hx).2

variable (v : Place ℚ)

omit l' in
private theorem pre_wAway (c) :
    p.wAway v (d + p.cut c) ≤ pre l m (q.wAway v (e + q.cut c)) := by
  apply iSup_le
  intro b
  apply iSup_le
  intro h
  rw [add_assoc,← cut_add]
  exact (into l m _).trans ((pre l m).monotone (by
    rw [cut_add,← add_assoc]
    exact le_iSup₂_of_le b h le_rfl))

omit l' in
private theorem pre_duo (a b) :
    p.duo v a b d ≤ pre l m (q.duo v a b e) := by
  have i := pre_wAway l m v (Pi.single false (-a))
  have j := pre_wAway l m v (Pi.single true (-b))
  simp only [cut_x,cut_y,map_neg,← sub_eq_add_neg] at i j
  exact sup_le (i.trans ((pre l m).monotone le_sup_left))
    (j.trans ((pre l m).monotone le_sup_right))

private theorem pre_zAway {F} (g : Gentle F) :
    p.zAway v F d ≤ pre l m (q.zAway v F e) :=
  iSup_le fun c => iSup_le fun h =>
    (expose l l' m g c).trans ((pre l m).monotone (le_iSup₂_of_le c h le_rfl))

variable {v} {J : Type} {s : J → Echo K}

theorem prints_block (g : ∀ k i n, Gentle ((s k).deep i n))
    {x a b h} (hx : x ∈ p.block v a b d s h) :
    f x ∈ q.block v a b e s h := by
  simp only [block,Submodule.mem_iInf] at hx ⊢
  intro n
  have j (k) := pre_zAway l l' m v (g k (h k) n)
  have t : p.duo v a b d ⊔ (⨆ k, p.zAway v ((s k).deep (h k) n) d) ≤ pre l m
      (q.duo v a b e ⊔ (⨆ k, q.zAway v ((s k).deep (h k) n) e)) :=
    sup_le ((pre_duo l m v a b).trans ((pre l m).monotone le_sup_left))
      (iSup_le fun k => (j k).trans ((pre l m).monotone (le_sup_of_le_right (le_iSup_of_le k le_rfl))))
  exact (t (hx n)).2

end


omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma mirrors_id {r : Film K E A D'} (h : ∀ c, p.w (d + p.cut c) = r.w (e + r.cut c)) :
    p.Mirrors d r e id := by
  have h' : p.along d = r.along e := funext h
  unfold Mirrors
  rw [h']
  exact DrawsIso.of_id _

variable (l : p.Lit R) (l' : q.Lit R) (m : p.Mirrors d q e f)
include l l' m

omit l' in
theorem mirrors_inv {x} (hx : x ∈ p.w d) :
    ∃ g, q.Prints e p d g ∧ g (f x) = x := by
  obtain ⟨g,s,t,_⟩ := DrawsIso.inverse m (l.along_mono d).directed_le
  exact ⟨g,s.draws,t 0 (by simpa [along])⟩

theorem mirrors_z {F} (g : Gentle F) {x} (hx : x ∈ p.w d) :
    x ∈ p.z F d ↔ f x ∈ q.z F e := by
  obtain ⟨_,i,t⟩ := mirrors_inv l m hx
  exact ⟨prints_z l l' (DrawsIso.draws m) g, fun h => t ▸ prints_z l' l i g h⟩

theorem mirrors_block {J : Type} {s : J → Echo K}
    (g : ∀ k i n, Gentle ((s k).deep i n)) {x} (hx : x ∈ p.w d) (v a b h) :
    x ∈ p.block v a b d s h ↔ f x ∈ q.block v a b e s h := by
  obtain ⟨_,i,t⟩ := mirrors_inv l m hx
  exact ⟨prints_block l l' (DrawsIso.draws m) g, fun h => t ▸ prints_block l' l i g h⟩

end Film
end OAI.NumberTheory.Langlands.BlochKato.TP.Light
