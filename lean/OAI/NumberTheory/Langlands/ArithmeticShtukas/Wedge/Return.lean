module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Portal
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Stripe.StripeLaw
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-!
# Return along price portals
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge

open _root_.CategoryTheory DG Filter Topology

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {U : UFrame I}

section
variable [BUP.Law] [U.CI]

namespace Portal.Fits

variable {C : DGCat.{0}} [Stable C] {D : I → DGCat.{0}} [∀ i, Stable (D i)]
    {p : Portal U C D} {P : Price C.triCat} {Q : ∀ i, Price (D i).triCat}
    {r k : ℝ} {w : ∀ i, (D i).Obj → ℂ}
    (h : p.Fits P Q r) (b : ∀ᶠ i in U.f, (Q i).Capped (w i) k)
include h b

lemma descends : p.L.Descends w :=
  h.matchesNow.descends (b.mono fun _ e => e.charge) (b.mono fun _ e => e.bound)

lemma bulk :
    (p.L.nowPrice Q h.matchesNow.priced).Capped (p.L.functional w) k :=
  ⟨(h.descends b).isCharge, (b.exists.choose_spec).nn,
    (h.descends b).bound h.matchesNow (b.mono fun _ e => e.bound)⟩

omit [BUP.Law] [U.CI] b in
lemma pull (x : C.Obj) :
    p.L.functional w (p.f.obj x) = r • p.collect r w x :=
  ((p.f.collect_eq_iff_forall _ _ h.shows.pos.ne').mp rfl) x

lemma capped : P.Capped (p.collect r w) k where
  charge := (h.bulk b).charge.collect _ _
  nn := (h.bulk b).nn
  bound x := by
    have g := (h.bulk b).bound (p.f.obj x)
    rw [h.pull x, h.shows.mass, norm_smul, Real.norm_of_nonneg h.shows.pos.le,
      mul_left_comm k r] at g
    exact le_of_mul_le_mul_left g h.shows.pos

lemma costRep {Y : p.L.pre.Obj} {x : C.Obj} (i : p.L.ob Y ≅ p.f.obj x) :
    Tendsto (fun j => w j (Y.1 j)) U.f (𝓝 (r • p.collect r w x)) := by
  rw [← h.pull]
  exact (h.descends b).tendsto_of_iso i

lemma earn (s : Stripe) {x y} (e : p.Relates x y) :
    Tendsto (fun i => s.mark (Q i) (w i) (y i)) U.f
      (𝓝 (r • s.mark P (p.collect r w) x)) := by
  obtain ⟨Y, ⟨i⟩, j⟩ := e
  rw [← s.shows (h.bulk b).charge h.shows (fun t => h.pull t), ← s.iso (h.bulk b).charge i]
  exact (s.limit b h.matchesNow (h.bulk b) (h.descends b).tendsto _).congr'
    ((b.and j).mono fun _ t => s.iso t.1.charge t.2.some)

end Portal.Fits

namespace Badge

variable {G : Graph} {H : I → Graph} {J : Type*} {r k : ℝ}
    {X : J → Badge G} {Y : J → ∀ i, Badge (H i)}

lemma pays
    (b : ∀ j, ∀ᶠ i in U.f, (Y j i).Capped k)
    {p} (t : Picture.Scan (fun j => (X j).toPicture) (fun j i => (Y j i).toPicture)
      (U := U) p)
    (h : ∀ j, (X j).Paid (Y j) (p j) r) :
    PaysSomewhere U X Y r := by
  intro a
  obtain ⟨c,g⟩ := t a
  exact ⟨c, fun j s => by
    have q := (h j).toFits.earn (b j) s (g j)
    rw [(h j).pay] at q
    exact q⟩

omit [BUP.Law] [U.CI] in
lemma PaysSomewhere.below (p : PaysSomewhere U X Y r)
    (pos : 0 < r)
    {j l : J} (g : ∀ᶠ i in U.f, Below k (Y j i) (Y l i)) :
    Below k (X j) (X l) := by
  intro a s
  obtain ⟨b,h⟩ := p a
  have f := Coarser.limit (g.mono fun i e => e (b i) s) (h j s) (h l s)
  simpa only [smul_smul, inv_mul_cancel₀ pos.ne', one_smul] using
    f.scale (inv_nonneg.mpr pos.le)

end Badge
end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
