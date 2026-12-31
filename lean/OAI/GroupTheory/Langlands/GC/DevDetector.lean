module

public import OAI.GroupTheory.Langlands.GC.Frame
public import OAI.GroupTheory.Langlands.GC.Detect
public import OAI.GroupTheory.Langlands.GC.Detector.Detector

/-!
# Detector devissage
-/

public section

namespace OAI.GroupTheory.Langlands.GC

variable {Δ J : Type} [Group Δ] [Group J] [TopologicalSpace J]

theorem Incl.Over.split_co {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {c : Cover G Δ} {P : Subgroup Δ} {j : Incl J G}
    (o : Incl.Over c P j) {A : GMod J} (h : o.cover.Split A) :
    c.Split (j.co A) := by
  intro g hg x
  funext i
  have q : c.q (j.rep i * g * (j.rep i)⁻¹) = 1 := by rw [map_mul,map_inv,map_mul,hg,
    mul_one,mul_inv_cancel]
  obtain ⟨y,hy⟩ := (o _).mpr (q.symm ▸ P.one_mem)
  have e : j.rep i * g = j.r y * j.rep i := by rw [hy,inv_mul_cancel_right]
  rw [j.co_act,e,j.val_left,j.val_rep]
  exact h y (Subtype.ext (show c.q (j.r y) = 1 by rw [hy,q])) _

namespace Detector

open NumberTheory.Langlands

variable {S : Finset (Place ℚ)} {p : ℕ} {N N' : OpenNormalSubgroup (AbsGal ℚ)}
  {c : Cover (GS S) Δ}

private theorem level (a : Align N' c)
    {A : GMod (GS S)} (h : A.FiniteP p) (k : Kills p A) (s : c.Split A) :
    Level p N' A :=
  ⟨⟨h.finite,h.discrete,k⟩,fun g hg ↦ s.residual _ ((a g).mpr hg)⟩

variable [Fact p.Prime] (F : Frame S p)

theorem level_mu (a : Align N' c) (s : c.Split F.μ) : Level p N' F.μ :=
  level a F.dual.finiteP_tor (F.D.kills_tor p) s

omit [Fact p.Prime] in
private theorem testable [NeZero p] {D : GMod (GS S)} {X : DM p D} {t}
    (q : (Test.compact (GS.locs S) p t).Quality X) (k : Kills p X.A)
    (d : Detected (GS.locs S) X.B) :
    Testable p (D.tor p) X.B := by
  intro x hx
  obtain ⟨B,f,g,e,hb,kb,sb,h1,h2⟩ := Test.detect q k d x hx
  exact ⟨B,f,g,e,⟨hb.finite,hb.discrete,kb⟩,sb,h1,h2⟩

theorem devissage [Finite Δ] {P : Sylow p Δ} {j : Incl J (GS S)}
    (a : Align N' c) (n : N' ≤ N)
    (o : Incl.Over c P j) (s : c.Split F.μ)
    (d : Detected (GS.locs S) (F.base j))
    (q : F.T.Core c) :
    Devissage p N N' F.μ := by
  intro U base step retract A h
  have := F.dual.discrete
  have lh {B : GMod J} (b : B.FiniteP p) (k : Kills p B) (sb : o.cover.Split B) :
      Level p N' (j.co B) :=
    level a (j.finiteP B b) (fun _ ↦ funext fun _ ↦ k _) (o.split_co sb)
  have k := F.D.kills_tor p
  obtain ⟨l⟩ := (o.split s).line P.2 k F.dual.card_tor
  have sm := o.split s
  have m := lh l.finiteP k sm
  have u : U (F.base j) := by
    let X := induced F.dual j l
    have qx := q X m.kills (o.split_co sm)
    apply base m
    exact testable qx m.kills d

  have af := h.toResidual.finiteP
  have sa := (a.residual n h.split).split h.kills
  obtain ⟨r,hr⟩ := Incl.retract_coprime h.kills o.coprime
  apply retract _ r hr (level a af h.kills sa) (lh (af.res j.r) h.kills (o.split sa))
  refine Cover.induction_line l P.2 (fun B _ ↦ Kills p B → o.cover.Split B → U (j.co B))
    ?_ ?_ (af.res j.r) (o.split sa) h.kills h.kills (o.split sa)
  · intro B b z kb sb
    refine base (lh b kb sb) (fun x hx ↦ False.elim (hx ?_))
    have h1 : Kills 1 (j.co B) := Kills.of_subsingleton
    exact (one_smul _ x).symm.trans (h1.Hc _ _ x)
  · intro B C f g ses b w ih kb sb
    have kw := kb.surj ses.surj
    have sw := sb.surj g ses.surj
    exact step (j.map f) (j.map g) (j.map_ses f g ses) m (lh b kb sb)
      (lh w kw sw) u (ih kw sw)

end Detector

end OAI.GroupTheory.Langlands.GC
