module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.EulerCoordinates
public import OAI.AlgebraicGeometry.ZilberPink.Pink.ShearTransforms
public import OAI.AlgebraicGeometry.ZilberPink.Pink.AtomTests
public import OAI.AlgebraicGeometry.ZilberPink.Pink.LieCentralizers

/-!
# Testing via prime and Jacobi atoms
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge PointedDomain

attribute [local instance 100] LieRing.ofAssociativeRing

variable {P : PointedDomain → Prop} {m : PointedDomain} {x : m.dom} {X : m.P.lie}

lemma hush_ex {G H : QGrp} {h : Hodge G} {j : Hodge H} {X}
    (hx : X ∈ h.hush j) (t : ℝ) :
    inl H (G.ex (t • X)) ∈ (h.pair j).mumfordTate.inside := by
  rw [(inl H).map_ex]
  exact (h.pair j).mumfordTate.ex_mem ((show t • X ∈ h.hush j from
    (h.hush j).smul_of_tower_mem _ hx).1)

namespace AtomFamily

variable (s : AtomFamily P)
include s

variable {n : Type} [Fintype n] [DecidableEq n]
  {k : Hodge (gl n)} {ψ β : Matrix n n ℂ} {v : n → ℂ} {c : ℂ}

lemma hears (a : PositivePairing k ψ) (r : IsRationalPoint ℝ v) (c : ℂ) :
    ∃ m, P m ∧ ∃ z, Nonempty (ShearCoordinates (m.h z) k ψ v c) := by
  rcases isEmpty_or_nonempty n with e | e
  · obtain ⟨m,h,g⟩ := s.jac (Dummy.shear c)
    rw [show v = 0 from Subsingleton.elim ..]
    exact ⟨m,h,silent g k ψ⟩
  · let S := a.shear e v r c
    obtain ⟨m,h,g⟩ := s.jac S
    exact ⟨m,h,S.ping g⟩

lemma no_sound (u : Mute P x X)
    (a : PositivePairing k ψ) (b : ShearCalibration k.J β) (r : IsRationalPoint ℝ v)
    (l : ShearCoordinates (m.h x) k β v c) (t : ℝ) :
    let g := m.P.ex (t • X)
    l.w g = 0 ∧ l.d g = 0 := by
  obtain ⟨ψ₁,ψ₂,a₁,a₂,d⟩ := b.diff a
  obtain ⟨b₁,h₁,z₁,⟨p₁⟩⟩ := s.hears a₁ r c
  obtain ⟨b₂,h₂,z₂,⟨p₂⟩⟩ := s.hears a₂ r 0
  let j := (b₁.h z₁).pair (b₂.h z₂)
  let p := p₁.pull j fst (pair_fst _ _)
  let q := p₂.pull j snd (pair_snd _ _)
  have hx : X ∈ (m.h x).hush j := u _ (s.pair h₁ h₂) (pairPt z₁ z₂)
  let h := (m.h x).pair j
  let L := l.pull h fst (pair_fst _ _)
  let R := p.pull h snd (pair_snd _ _)
  let T := q.pull h snd (pair_snd _ _)
  intro g
  have hg : both g 1 ∈ h.mumfordTate.inside := hush_ex hx t
  have ew : l.w (fst (both g (1 : b₁.P.pair b₂.P))) = p.w (snd (both g 1)) := L.sync_w R hg
  have ed : l.d (fst (both g (1 : b₁.P.pair b₂.P))) = p.d (snd (both g 1)) - q.d (snd (both g 1)) :=
    L.sync_d R T d (sub_zero _) hg
  rw [fst_both,snd_both,p.w_one] at ew
  rw [fst_both,snd_both,p.d_one,q.d_one,sub_zero] at ed
  exact ⟨ew,ed⟩

/-- Key reduction: prime and Jacobi tests suffice. -/
theorem testing : Test P := by
  obtain ⟨m₀,h₀,-⟩ := s.jac (Dummy.shear 0)
  apply s.test ⟨_,h₀⟩
  intro m x X u hx
  have stock : (m.h x).HodgeLaws m.D.stain := m.D.stock _
  obtain ⟨D⟩ := stock.varnish.dial
  obtain ⟨p⟩ := RadLayer.mid.plate stock.varnish.drop
  obtain ⟨ψ,a⟩ := p.audible stock
  apply D.eu.no_comm hx
  rw [← keep_lie]
  refine ((steam_slice (keep_closed D.θ)).mem_iff X).mpr (fun t =>
    (mem_keep D.θ _).mpr (sub_eq_zero.mp ?_))
  have silent (i j) := s.no_sound u a (p.scroll_bow i j stock.varnish)
    (D.middle_real p) (D.ping p i j) t
  exact D.Δ_zero p _ (fun i j => (silent i j).1) (fun i j => (silent i j).2)
