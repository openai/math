module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Ambient
public import OAI.NumberTheory.BSD.C06.LexCut.Width

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07

variable [RFClosed]
variable {S : ArithSys} {E G : Geo} {cv ch : Color}
variable {κ η : Type} [Finite κ] [Finite η] {Y Z J : Scope}
variable (C : Coupled S E G cv ch κ η Y Z J)

namespace Coupled

open OrderDual

/-- Compatibility of a generic Lex cut and a family at fitted diagonals. -/
@[expose] def Reads (X : C.F.gen.Cut) (U : ∀ a c, (C.board a c).obj.DCut) : Prop :=
  ∀ a c, C.Fit a c →
    (C.splitMap a c).fiber.map (X.eval (C.wt a c)) = ofDual (U a c)

def ofBoard (U : ∀ a c, (C.board a c).obj.DCut) : C.F.gen.Cut :=
  letI : Nonempty C.F.gen.Cut := ⟨⊤⟩
  Classical.epsilon (fun X => C.Reads X U)

theorem reads_ofBoard {U} (hex : ∃ X, C.Reads X U) : C.Reads (C.ofBoard U) U :=
  Classical.epsilon_spec hex

@[expose] section

def slot (b : Box) : C.F.gen.Cut :=
  C.ofBoard (fun a c => (C.board a c).slot b)

def v (i : κ) (g : Dyad) (d : ℝ) : C.F.gen.Cut :=
  C.ofBoard (fun a c => (C.board a c).v (.axis i) g d)

def h (j : η) (g : Dyad) (k : ℝ) : C.F.gen.Cut :=
  C.ofBoard (fun a c => (C.board a c).h j g k)

def rect (i : κ) (j : η) (τ g : Dyad) (d k : ℝ) : C.F.gen.Cut :=
  C.v i g d ⊔ C.h j (g+τ) k

def diag (i : κ) (j : η) (τ : Dyad) (l e : ℝ) : C.F.gen.Cut :=
  ⨅ g, ⨅ t : TriIdx C.B l e, C.slot t.b ⊔ C.rect i j τ g t.d t.k

theorem diag_eq (i j τ l e) :
    toDual (C.diag i j τ l e) =
    diagCut C.B (fun b => toDual (C.slot b))
      (fun g d k => toDual (C.rect i j τ g d k)) l e :=
  rfl

variable {ι : Type}

def diags (i : ι → κ) (j : ι → η) (τ : ι → Dyad) (l e : ι → ℝ) : C.F.gen.Cut :=
  ⨆ t, C.diag (i t) (j t) (τ t) (l t) (e t)

variable [Fintype ι]

def corner (i : ι → κ) (j : ι → η) (τ : ι → Dyad) {l e : ℝ}
    (p : ConeIdx ι Dyad C.B l e) : C.F.gen.Cut :=
  C.slot p.b ⊔ ⨆ t, C.rect (i t) (j t) (τ t) (p.g t) (p.d t) (p.k t)

def cone (i : ι → κ) (j : ι → η) (τ : ι → Dyad) (l e : ℝ) : C.F.gen.Cut :=
  ⨅ p : ConeIdx ι Dyad C.B l e, C.corner i j τ p

theorem cone_eq (i : ι → κ) (j τ l e) :
    toDual (C.cone i j τ l e) =
    coneCut C.B (fun b => toDual (C.slot b))
      (fun t g d k => toDual (C.rect (i t) (j t) (τ t) g d k)) l e :=
  rfl

/-- Diagonal threshold. -/
def cap (a : κ → ℚ) (c : η → ℚ) (i : κ) (j : η) : ℝ :=
  harm (C.B.band.lower * a i) (c j)

end

section

variable (i : κ) (j : η) (τ : Dyad) {l l' e e' : ℝ}

theorem diag_mono (hl : l ≤ l') (he : e' ≤ e) :
    C.diag i j τ l e ≤ C.diag i j τ l' e' := by
  rw [← toDual_le_toDual, diag_eq, diag_eq]
  exact diagCut_mono le_rfl hl he

theorem diag_le (g : Dyad) {b : Box} (hb : b ≤ C.B) {d k : ℝ} (hd : 0 ≤ d) (hk : 0 ≤ k)
    (bound : l * b.h + (b.band.upper * d + k) ≤ e) :
    C.diag i j τ l e ≤ C.slot b ⊔ C.rect i j τ g d k :=
  iInf_le_of_le g (iInf_le_of_le (⟨b, hb, d, k, hd, hk, bound⟩ : TriIdx C.B l e) le_rfl)

theorem diag_nonpos (hl : 0 < l) (he : e ≤ 0) : C.diag i j τ l e = ⊤ := by
  refine top_unique (le_iInf₂ fun g t => ?_)
  have hp := add_pos_of_pos_of_nonneg (mul_pos hl t.b.pos)
    (add_nonneg (mul_nonneg t.b.band.upper_pos.le t.hd) t.hk)
  exact (hp.not_ge (t.bound.trans he)).elim

end

variable {ι : Type} (i : ι → κ) (j : ι → η) (τ : ι → Dyad)

theorem diag_le_diags (l e : ι → ℝ) (t : ι) :
    C.diag (i t) (j t) (τ t) (l t) (e t) ≤ C.diags i j τ l e :=
  le_iSup (fun s => C.diag (i s) (j s) (τ s) (l s) (e s)) t

theorem diags_mono {l l' e e' : ι → ℝ} (hl : l ≤ l') (he : e' ≤ e) :
    C.diags i j τ l e ≤ C.diags i j τ l' e' :=
  iSup_mono (fun t => C.diag_mono _ _ _ (hl t) (he t))

theorem diags_single [Subsingleton ι] (l e) (t : ι) :
    C.diags i j τ l e = C.diag (i t) (j t) (τ t) (l t) (e t) := by
  refine le_antisymm (iSup_le fun s => ?_) (C.diag_le_diags i j τ l e t)
  cases Subsingleton.elim s t
  exact le_rfl

variable [Fintype ι] {l l' e e' : ℝ}

theorem cone_mono (hl : l ≤ l') (he : e' ≤ e) :
    C.cone i j τ l e ≤ C.cone i j τ l' e' := by
  rw [← toDual_le_toDual, cone_eq, cone_eq]
  exact coneCut_mono le_rfl hl he

theorem cone_le_corner (p : ConeIdx ι Dyad C.B l e) :
    C.cone i j τ l e ≤ C.corner i j τ p :=
  iInf_le _ p

theorem diag_le_cone (l e) (t : ι) :
    C.diag (i t) (j t) (τ t) l e ≤ C.cone i j τ l e := by
  rw [← toDual_le_toDual, cone_eq, diag_eq]
  exact coneCut_le_diagCut t

theorem diags_le_cone (l e : ℝ) :
    C.diags i j τ (fun _ => l) (fun _ => e) ≤ C.cone i j τ l e :=
  iSup_le (fun t => C.diag_le_cone _ _ _ _ _ t)

theorem cone_single [Subsingleton ι] (l e) (t : ι) :
    C.cone i j τ l e = C.diag (i t) (j t) (τ t) l e := by
  apply toDual.injective
  rw [cone_eq, diag_eq]
  exact coneCut_eq_diagCut t

end Coupled
end OAI.NumberTheory.BSD.C07
