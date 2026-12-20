module
public import OAI.NumberTheory.EllipticRank.Oscillator.Cinema

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX
set_option synthInstance.maxSize 4096

open Tunnel Playbill
set_option linter.unusedSectionVars false

private theorem selection {I A : Type} [Nonempty A] (R : I → A → A → Prop) :
    ∃ p r : I → A, ∀ i, (∃ a b, R i a b) → R i (p i) (r i) := by
  choose! p r h using show ∀ i, (∃ a b, R i a b) → (∃ a b, R i a b) from fun _ => id
  exact ⟨p,r,h⟩

section
variable {E : EC.Env} {I : NSA.Obj.{0}}

@[internal] def Filmsame (r : Chart E) (i : Actor E) (q : HPerm (Packet E)) :=
  (hitEar (q * r (ifst i) (ifst (isnd i))))⁻¹ (seen i)

@[internal] def onAir (q : HPerm (Packet E)) :=
  Playbill.screen (opack fun _ => opack fun _ => q)

lemma air_sat (q : HPerm (Packet E)) (t r d w) :
    onAir q (satActor t r d w) = satActor t r d (hitEar q w) := by
  rw [onAir,screen_sat]; standardize; rfl

@[simp] lemma air_tile (q : HPerm (Packet E)) (i) : ifst (onAir q i) = ifst i :=
  tile_screen ..

@[simp] lemma Filmsame_air (q : HPerm (Packet E)) (r : Chart E) (i) :
    Filmsame r (onAir q (Playbill.screen r i)) q = seen i := by
  obtain ⟨t,k,d,w,rfl⟩ := as_sat i
  rw [screen_sat,air_sat]
  simp [Filmsame,hitEar_mul, mul_inv_rev]

end

variable [PlaceAPI] [Rails] {z : Archive} [z.Ukulele] [z.Printer] [z.Weld] [z.PrinterOK]
  {s : Slot} {l : Low s} {I : NSA.Obj.{0}} {X : Packet z.E ⟶ᵢ I} {strong : Hy Bool}
  {x y : z.Cast} {u v : z.LaneFilm}

@[internal] def Focus (u : z.LaneFilm) (q : HPerm (Packet z.E)) (p r : Chart z.E) (A : ActorMat z.E) :=
  ∀ i j, A i j ≠ 0 → Filmsame r i q = decode p j ∧ u (ifst i) = u (ifst j)

variable {a : (z.Pool s).Aut} {f : z.k.Iris → ActorMat z.E}

lemma triple_set {I A : Type} (R : I → A → A → Prop) :
    ∃ T : Set (I × A × A), ∀ i a b, R i a b ↔ (i,a,b) ∈ T :=
  ⟨fun p => R p.1 p.2.1 p.2.2, fun _ _ _ => Iff.rfl⟩

lemma simultaneous {I A : NSA.Obj.{0}} [Nonempty A] (R : I → A → A → Prop)
    (h : ∃ T : IPred (I ×ᵢ A ×ᵢ A), ∀ i a b, R i a b ↔ ipair i (ipair a b) ∈ T) :
    ∃ p r : I ⟶ᵢ A, ∀ i, (∃ a b, R i a b) → R i (p i) (r i) := by
  rcases h with ⟨T,e⟩
  simp only [e]
  have ne : Nonempty A := inferInstance
  standardize with ne
  exact selection _

private lemma Badge.gather (h : z.Badge a f)
    {q : HPerm (Packet z.E)}
    (charts : ∀ i : z.k.Iris, z.Stop s i.p →
      ∃ p r, z.Admit X strong p ∧ z.Admit X strong r ∧ Focus (z:=z) u q p r (f i)) :
    ∃ p r : Irises z.E ⟶ᵢ Chart z.E, ∀ i : z.k.Iris, z.Stop s i.p →
      z.Admit X strong (p i) ∧ z.Admit X strong (r i) ∧ Focus (z:=z) u q (p i) (r i) (f i) := by
  let C := z.songbook.catalog
  let P : Chart z.E → Prop := AdmitFilm (z:=z) C X strong
  have h' := h
  obtain ⟨-,m,-,-,me⟩ := h'
  obtain ⟨p,r,k⟩ : ∃ p r : Irises z.E ⟶ᵢ Chart z.E, ∀ i,
      (∃ p' r', P p' ∧ P r' ∧ Focus (z:=z) u q p' r' (m i)) →
      P (p i) ∧ P (r i) ∧ Focus (z:=z) u q (p i) (r i) (m i) := by
    apply simultaneous (fun i p r =>
      P p ∧ P r ∧ Focus (z:=z) u q p r (m i))
    unfold P; standardize; apply triple_set

  have focus (i : z.k.Iris) (s : z.Stop s i.p) :
      P (p i) ∧ P (r i) ∧ Focus (z:=z) u q (p i) (r i) (f i) := by
    rw [← me i s]
    apply k
    rw [me i s]
    exact charts i s
  exact ⟨p,r,focus⟩

private lemma rim (l : Low s) (p : Irises z.E ⟶ᵢ Chart z.E) :
    ∃ α : (z.Pool s).Aut, z.Sticker α (fun i => Playbill.screen (p i)) := by
  refine ⟨z.rally s (opack fun i => Playbill.screen (p i)),?_⟩
  convert z.sticker_rally l _
  standardize; rfl

private lemma perm_div {I : NSA.Obj.{0}} (p : HPerm I) (x : I) : p⁻¹ (p x) = x := by
  standardize; simp

private lemma perm_app {I : NSA.Obj.{0}} (p q : HPerm I) (x : I) : (p*q) x = p (q x) := by
  standardize; rfl

private lemma im {p r : Chart z.E} {A : ActorMat z.E}
    (b : z.Filmed l X strong x u) {q} (focus : Focus (z:=z) u q p r A) (n m')
    (ne : z.Treads
      (z.k.pm (onAir q * Playbill.screen r)⁻¹ * A * z.k.pm (Playbill.screen p)) n m') :
    x n = x m' := by
  let g := onAir q * Playbill.screen r
  have e := NF.pm_mul_apply g⁻¹ A (g n) (Playbill.screen p m')
  rw [perm_div] at e

  rw [Treads,NF.mul_pm_apply,e] at ne
  have edge := focus _ _ ne
  rw [show g n = onAir q (Playbill.screen r n) from perm_app _ _ _] at edge
  simp at edge
  rw [b.records n,b.records m',edge.1,edge.2]

/-- If at each relevant iris the matrix has focused charts (edge
agreement after gauge change; see `Focus`), can put these charts
together (`gather`), match exactly through the matrix in that
gauge (`cast`), absorb screen stickers (`screen_eq`), and finish
by uniform RMS for q. -/
lemma Badge.film (b : z.Filmed l X strong x u)
    (recY : z.Records y v) (ey : z.Exposed l (z.enact y)) (h : z.Badge a f)
    (thin : ∀ i : z.k.Iris, z.Stop s i.p → Sleek (f i))
    {q : HPerm (Packet z.E)} (near : z.Coincides u v q)
    (charts : ∀ i : z.k.Iris, z.Stop s i.p →
      ∃ p r, z.Admit X strong p ∧ z.Admit X strong r ∧ Focus (z:=z) u q p r (f i)) :
    a (z.onto l (z.enact x)) = z.onto l (z.enact y) := by
  obtain ⟨p,r,focus⟩ := h.gather charts
  obtain ⟨α,ha⟩ := rim (z:=z) l p
  obtain ⟨β,hb⟩ := rim (z:=z) l r
  have hab := (((z.sticker_poolPerm l (onAir q)).mul hb).inv.badge.mul h).mul ha.badge
  let F := z.onto l (z.enact x)
  have n : (((z.poolPerm s (onAir q) * β)⁻¹ * a) * α) F = F := by
    refine hab.cast b.exposed b.exposed
      (fun i hp => ((thin i hp).left_pm _).right_pm _) ?_
    intro i hp n m' ne
    exact im b (focus i hp).2.2 _ _ ne
  have n₁ : α F = F := screen_eq b (fun i hp => (focus i hp).1) ha
  have n₂ : β F = F := screen_eq b (fun i hp => (focus i hp).2.1) hb
  have n₃ : a F = z.poolPerm s (onAir q) F := by
    rw [Arena.Obj.Iso.mul_apply,n₁,Arena.Obj.Iso.mul_apply] at n
    apply_fun (z.poolPerm s (onAir q) * β) at n
    rwa [Arena.Obj.Iso.apply_inv_apply,Arena.Obj.Iso.mul_apply,n₂] at n
  rw [n₃]
  apply z.onto_perm _ _ _ b.exposed ey
  intro t r d
  have ex := b.records; unfold Records at ex recY
  simpa [air_sat,recY,ex] using near t

end OAI.NumberTheory.RankCircuits.Archive
