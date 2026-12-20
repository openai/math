module

public import OAI.NumberTheory.BSD.C07.Melt.Fridge
import OAI.NumberTheory.BSD.C04.Packet.Axialize

/-!
# Refrigerating a set of trial indices

Here all vertices (jars) are full, at the final diagonal normalization
for the root and with some fixed predetermined factors for the other
vertices. A shard is just the forward maps of an edge iso; this allows
for edge data filled by zero when an index is absent.

From readiness for all trial indices, we get a fridge (axializing the root).
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial

open ShaFiniteness Stage Obj RankCircuits.EC

variable [RFClosed]
variable {S : ArithSys} {E : Geo} {ι κ : Type} [Finite ι] [Finite κ]

structure Jar (S : ArithSys) (E : Geo) (ι : Type) [Finite ι] (c K : ℝ) where
  pkt : PacketSys S E ι
  mark : pkt.Mark (geoMarkAlg E .E)
  good : pkt.Valid .full c K
  valid : pkt.MarkValid mark

variable {c K : ℝ}

abbrev Jar.t (J : Jar S E ι c K) : Thermos S E ι where
  pkt := J.pkt
  marks := .ofFull J.pkt J.mark

theorem Jar.full (J : Jar S E ι c K) : J.t.Valid .full c K where
  pkt := J.good
  marks := Marks.valid_ofFull J.valid
  full _ := Marks.isFull_ofFull J.valid

/-- Potential edge (forward maps). -/
@[implicit_reducible] def Shard (T : Thermos S E ι) (U : Thermos S E κ) (p : Plug ι κ)
    (x : ℚ) (N : S.A.Bundle) :=
  ∀ a, T.X a ⟶ᴰ (U.X (p.pad x a)).rten N

section
variable {T : Thermos S E ι} {U : Thermos S E κ} {p : Plug ι κ} {x : ℚ} {N : S.A.Bundle}

def Ice.shard (e : Ice T U p x N) : Shard T U p x N := fun a => (e.iso a).hom

def Shard.Valid (f : Shard T U p x N) : Prop :=
  ∃ e : Ice T U p x N, e.Valid ∧ f = e.shard

theorem Ice.Valid.shard {e : Ice T U p x N} (h : e.Valid) : e.shard.Valid :=
  ⟨e, h, rfl⟩

end

namespace Cooling

abbrev width (i : Index) : ℚ := i.1.1.aq

def Square
    {T : Thermos S E ι} {U V : Thermos S E (ι ⊕ Unit)} {W : Thermos S E (ι ⊕ Bool)}
    {x y : ℚ} {M N : S.A.Bundle}
    (f : Shard T U .single x M) (g : Shard T V .single y N)
    (l : Shard U W .left y N) (r : Shard V W .right x M) : Prop :=
  ∀ a v,
    (AC.Bundle.assoc ..).hom ∘ᵦ
        (l (Plug.single.pad x a)).app v ⊗ₕᵦ M.id ∘ᵦ (f a).app v =
      AC.Bundle.id _ ⊗ₕᵦ (M.braid N).hom ∘ᵦ
        (AC.Bundle.assoc ..).hom ∘ᵦ
        (r (Plug.single.pad y a)).app v ⊗ₕᵦ N.id ∘ᵦ (g a).app v

variable (fuel : Index → S.A.Bundle) (scale : Index → ℝ)

structure Port (root : Jar S E ι 1 K) (i : Index) where
  one : Jar S E (ι ⊕ Unit) (scale i) K
  f : Shard root.t one.t .single (width i) (fuel i)

def Port.Joint {fuel scale} {root : Jar S E ι 1 K} {i j}
    (P : Port fuel scale root i) (Q : Port fuel scale root j) : Prop :=
  ∃ (pair : Jar S E (ι ⊕ Bool) (scale i * scale j) K)
    (l : Shard P.one.t pair.t .left (width j) (fuel j))
    (r : Shard Q.one.t pair.t .right (width i) (fuel i)),
    l.Valid ∧ r.Valid ∧ Square P.f Q.f l r

/-- Refrigeration property. -/
def Ready (E : Geo) (ι : Type) [Finite ι] (K : ℝ) (I : Set Index) : Prop :=
  ∃ (root : Jar S E ι 1 K) (P : ∀ i ∈ I, Port fuel scale root i),
    (∀ i hi, (P i hi).f.Valid) ∧ ∀ i hi j hj, i ≠ j → (P i hi).Joint (P j hj)

omit [RFClosed] in
private theorem cancel {A : AC} {X Y Z : A.Bundle} (f : X ⟶ᵦ Y) (e : Y ≅ᵦ Z) :
    f = e.symm.hom ∘ᵦ e.hom ∘ᵦ f := by
  rw [← AC.Bundle.Hom.comp_assoc]
  simp

private theorem Square.flipped
    {T : Thermos S E ι} {U V : Thermos S E (ι ⊕ Unit)} {W : Thermos S E (ι ⊕ Bool)}
    {x y : ℚ} {M N : S.A.Bundle}
    {f : Shard T U .single x M} {g : Shard T V .single y N}
    {l : Shard U W .left y N} {r : Shard V W .right x M}
    (h : Square f g l r) (a v) :
    (l (Plug.single.pad x a)).app v ⊗ₕᵦ M.id ∘ᵦ (f a).app v =
      (AC.Bundle.rightComm ..).hom ∘ᵦ
        (r (Plug.single.pad y a)).app v ⊗ₕᵦ N.id ∘ᵦ (g a).app v := by
  rw [AC.Bundle.rightComm_hom, AC.Bundle.Hom.comp_assoc, AC.Bundle.Hom.comp_assoc, ← h]
  exact cancel _ _

end Cooling

namespace Thermos

variable (T : Thermos S E ι)

omit [RFClosed] [Finite ι] in
private theorem diag (i : ι) (u) : (axisInc i u).IsDiag :=
  (Herm.isDiag_pad _).mpr (fun _ _ h => (h (Subsingleton.elim ..)).elim)

private def ax : Thermos S E ι where
  pkt := T.pkt.axialize
  marks := ⟨fun i => T.pkt.axializeMark (T.marks i) (diag i)⟩

private theorem ax_valid (h : T.Valid .full c K) : T.ax.Valid .axial c K where
  pkt := h.pkt.axialize
  marks := {
    commuting := fun i j a b =>
      PacketSys.axializeMark_commute (diag i) (diag j) (h.marks.commuting i j a b)
    mark := fun i => (h.marks.mark i).axialize (diag i)
  }
  full he := by cases he

private def axIso (a) : T.ax.X a ≅ᴰ T.X a :=
  (T.pkt.axializeIso (Herm.isDiag_diag a)).rf

private theorem ax_mark (a b i s) :
    (T.axIso b).hom ∘ᴰ T.ax.mark i s a b =
      T.mark i s a b ∘ᴰ (T.axIso a).hom := by
  simpa only [Hom.rf_comp] using! congrArg Hom.rf (T.pkt.axializeIso_mark
    (Herm.isDiag_diag a) (Herm.isDiag_diag b) (T.marks i) (diag i) s)

private theorem ax_wall (a b) {q} (hq : PktMode.axial.Active q) :
    (T.axIso b).hom ∘ᴰ T.ax.wall q a b =
      T.wall q a b ∘ᴰ (T.axIso a).hom := by
  simpa only [Hom.rf_comp] using! congrArg Hom.rf (T.pkt.axializeIso_wall
    (Herm.isDiag_diag a) (Herm.isDiag_diag b) hq)

private theorem ax_pkt (a B w i g r) :
    ((T.axIso a).hom.slot B w).fiber.dmap (T.pktCut a B w i g r) =
      T.ax.pktCut a B w i g r :=
  T.pkt.axializeIso_pkt _ (Col.isAxis_axis i) ..

end Thermos

namespace Ice
variable {T : Thermos S E ι} {U : Thermos S E κ} {p : Plug ι κ} {x : ℚ} {N : S.A.Bundle}

private def ax (e : Ice T U p x N) : Ice T.ax U p x N where
  iso a := (T.axIso a).trans (e.iso a)

open BDiag.Hom in
private theorem Valid.ax {e : Ice T U p x N} (h : e.Valid) : e.ax.Valid where
  pkt {a} ha B w i g r := by
    rw [← T.ax_pkt, ← h.pkt ha]
    exact Hom.comp_dmap _ _ _
  mark ha hb i s := by
    simp only [Ice.ax, BDiag.Iso.trans_hom]
    rw [comp_assoc, T.ax_mark, ← comp_assoc, h.mark ha hb, comp_assoc]
  wall ha hb q hq := by
    simp only [Ice.ax, BDiag.Iso.trans_hom]
    rw [comp_assoc, T.ax_wall _ _ hq, ← comp_assoc, h.wall ha hb q hq, comp_assoc]

end Ice

namespace Cooling

variable {fuel : Index → S.A.Bundle} {scale : Index → ℝ}

theorem Ready.fridge (h : Ready fuel scale E ι K Set.univ) :
    ∃ F : Fridge S E ι fuel, F.Valid K := by
  obtain ⟨X, P, hp, hj⟩ := h
  choose e he eq using fun i => hp i trivial
  choose Y l r hl hr sq using fun i j => hj i trivial j trivial
  choose L hL eL using hl
  choose R hR eR using hr
  let F : Fridge S E ι fuel := {
    root := X.t.ax
    one i := (P i trivial).one.t
    pair h := (Y _ _ h).t
    ice i := (e i).ax
    left h := L _ _ h
    right h := R _ _ h
  }
  refine ⟨F, {
    root := X.t.ax_valid X.full
    one i := ⟨_, (P i trivial).one.full⟩
    pair h := ⟨_, (Y _ _ h).full⟩
    ice i := (he i).ax
    left h := hL _ _ h
    right h := hR _ _ h
    square := ?_
  }⟩
  intro i j hij a _ v
  have p := sq i j hij
  rw [eq i, eq j, eL, eR] at p
  exact congrArg (fun f => f ∘ᵦ (X.t.axIso a).hom.app v) (p.flipped a v)

end Cooling
end OAI.NumberTheory.BSD.C07.Trial
