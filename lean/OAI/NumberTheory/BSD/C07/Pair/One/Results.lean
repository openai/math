module

public import OAI.NumberTheory.BSD.C07.Pair.Base

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C07

open HeckeWeil.AR

/-- Integral on `[0,cap]` of `max (e - l*t) 0` (`l > 0`). -/
def primitive (l e cap : ℝ) : ℝ :=
  ((max e 0)^2 - (max (e - l * cap) 0)^2) / (2 * l)

namespace Coupling

variable {L : Type*} {G : Type*} [RankLat L]

def tri (p : Coupling L G) (a : Age L) (cap l e : ℝ) (g : G) : L :=
  ⨆ (u : ℝ) (_ : 0 ≤ u) (_ : u ≤ cap) (b : ℝ) (_ : 0 ≤ b) (c : ℝ) (_ : 0 ≤ c)
    (_ : l * u + b + c ≤ e), a.boxlet u ⊓ p.rect g b c

def diag (p : Coupling L G) (a : Age L) (cap l e : ℝ) : L :=
  ⨆ g, p.tri a cap l e g

variable {p : Coupling L G} {a : Age L} {cap l e : ℝ}

theorem rect_le_tri (p : Coupling L G) (a : Age L) (g : G)
    {u b c : ℝ} (hu : 0 ≤ u) (hcap : u ≤ cap) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : l * u + b + c ≤ e) : a.boxlet u ⊓ p.rect g b c ≤ p.tri a cap l e g := by
  unfold tri
  exact le_iSup_of_le u (le_iSup_of_le hu (le_iSup_of_le hcap
    (le_iSup_of_le b (le_iSup_of_le hb (le_iSup_of_le c (le_iSup_of_le hc (le_iSup_of_le he le_rfl)))))))

theorem tri_le {g : G} {x : L}
    (h : ∀ u, 0 ≤ u → u ≤ cap → ∀ b, 0 ≤ b → ∀ c, 0 ≤ c → l * u + b + c ≤ e →
      a.boxlet u ⊓ p.rect g b c ≤ x) : p.tri a cap l e g ≤ x := by
  simpa only [tri, iSup_le_iff]

theorem tri_le_diag (g : G) : p.tri a cap l e g ≤ p.diag a cap l e := le_iSup _ g

theorem rect_le_diag (p : Coupling L G) (a : Age L) (g : G)
    {u b c : ℝ} (hu : 0 ≤ u) (hcap : u ≤ cap) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : l * u + b + c ≤ e) : a.boxlet u ⊓ p.rect g b c ≤ p.diag a cap l e :=
  (p.rect_le_tri a g hu hcap hb hc he).trans (tri_le_diag g)

theorem diag_le {x : L}
    (h : ∀ g u, 0 ≤ u → u ≤ cap → ∀ b, 0 ≤ b → ∀ c, 0 ≤ c → l * u + b + c ≤ e →
      a.boxlet u ⊓ p.rect g b c ≤ x) : p.diag a cap l e ≤ x :=
  iSup_le fun g => tri_le (h g)

theorem tri_mono (g : G) {cap' e' : ℝ} (hc : cap ≤ cap') (he : e ≤ e') :
    p.tri a cap l e g ≤ p.tri a cap' l e' g :=
  tri_le fun _ hu hcap _ hb _ hd h =>
    p.rect_le_tri a g hu (hcap.trans hc) hb hd (h.trans he)

theorem diag_mono {cap' e' : ℝ} (hc : cap ≤ cap') (he : e ≤ e') :
    p.diag a cap l e ≤ p.diag a cap' l e' :=
  iSup_mono fun g => tri_mono g hc he

theorem tri_le_boxlet (g : G) : p.tri a cap l e g ≤ a.boxlet cap :=
  tri_le fun _ _ hcap _ _ _ _ _ => inf_le_left.trans (a.mono hcap)

theorem diag_le_boxlet : p.diag a cap l e ≤ a.boxlet cap :=
  iSup_le tri_le_boxlet

/-- Results of single-pair geometry. -/
structure DiagGood (p : Coupling L G) (a : Age L) (ν : ℝ) : Prop where
  /-- Directness of rectangles, even modulo a vertical packet at a fresh label. -/
  direct (s : Finset G) (b c : G → ℝ) (g : G) (hg : g ∉ s) {d : ℝ}
    (hd : 0 ≤ d) (hd' : d < p.v.width)
    (hb : ∀ i ∈ s, 0 ≤ b i) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hbc : ∀ i ∈ s, b i + c i ≤ harm (p.v.width - d) p.h.width)
    (hs : ∑ i ∈ s, b i ≤ p.v.width - d + p.h.width) :
    gap (s.sup fun i => p.rect i (b i) (c i)) (p.v.pkt g d) =
      total L * (∑ i ∈ s, b i * c i) / (p.v.width * p.h.width)
  len_diag {cap l e : ℝ} (hc : 0 ≤ cap) (hc' : cap ≤ a.height)
    (hl : ν ≤ l) (he : e ≤ harm p.v.width p.h.width) :
    len (p.diag a cap l e) =
      total L * primitive l e cap / (a.height * harm p.v.width p.h.width)
  len_inf_vert {cap l e : ℝ} (hc : 0 ≤ cap) (hc' : cap ≤ a.height)
    (hl : ν ≤ l) (he : e ≤ harm p.v.width p.h.width / 4) (g : G)
    {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ p.v.width / 4) :
    len (p.diag a cap l e ⊓ p.v.pkt g d) =
      total L * d * primitive l e cap / (a.height * p.v.width * p.h.width)
  replace_vert {cap l e : ℝ} (hc : 0 ≤ cap) (hc' : cap ≤ a.height)
    (hl : ν ≤ l) (he : e ≤ harm p.v.width p.h.width / 4) (g : G)
    {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ p.v.width / 4) :
    p.tri a cap l (e + d) g ≤ p.diag a cap l e ⊔ p.v.pkt g d
  grid {cap l e : ℝ} (hc : 0 ≤ cap) (hc' : cap ≤ a.height)
    (hl : ν ≤ l) (he : e ≤ harm p.v.width p.h.width / 4)
    (s : Finset G) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ harm p.v.width p.h.width / 4)
    (hs : p.v.width + p.h.width ≤ s.card * d) :
    p.diag a cap l e ≤
      ⨆ (g ∈ s) (u : ℝ) (_ : 0 ≤ u) (_ : u ≤ cap) (_ : l * u ≤ e),
        a.boxlet u ⊓ p.rect g d (e - l * u + d)
  gate {l e : ℝ} (hl : ν ≤ l) (he : e ≤ harm p.v.width p.h.width / 4)
    (g : G) {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ e) :
    p.diag a a.height l e ⊓ p.h.pkt g k ≤ p.v.pkt g (e + k)
  touch {l e s : ℝ} (hl : ν ≤ l) (he : l * a.height ≤ e) (hs : e ≤ s)
    (hs' : s ≤ harm p.v.width p.h.width / 2) (g : G) :
    total L * (s * (e - l * a.height) - 2 * e^2) / (p.v.width * p.h.width) ≤
      len (p.diag a a.height l e ⊓ p.rect g s s)

end Coupling

end OAI.NumberTheory.BSD.C07
