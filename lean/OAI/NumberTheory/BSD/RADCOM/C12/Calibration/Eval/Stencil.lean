module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Eval
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Eventual
import OAI.NumberTheory.BSD.RADCOM.Pencil.Domain
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.BridgeAPI
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Standard

/-! Stencil implementation by assigning maps to axes at growing level. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C12

open Coh Sheet CategoryTheory Filter

variable {T : Tower} [T.Bridge] {W : Coh} {X : AG.Space KB} {S : Finset ℕ}
  {u v : HMat ℕ} {κ : Type*} {n : κ → ℕ} {H : Ultrafilter κ}

namespace Stencil

def std (f : X ⟶ T.X) (N : ℕ) : Stencil T X where
  line u := (T.levelLine N u).pull f
  sec u v t := f.comap (T.levelSection N (v-u) t)

variable (f : X ⟶ T.X)

lemma line_zero (N) : (std f N).line 0 = 0 := by
  simp [std, T.levelLine_zero]

lemma standard (hu : u.Allowed) :
    ∀ᶠ N in divFilter, (N ^ 2 • u).Standard True color :=
  hu.eventually_doubled_sq.mono fun _ h => h.standard

lemma line_add (hu : u.Allowed) (hv : v.Allowed) :
    ∀ᶠ N in divFilter,
      (std f N).line (u+v) = (std f N).line u + (std f N).line v := by
  filter_upwards [standard hu, standard hv] with N a b
  dsimp only [std]
  rw [T.levelLine_add a b, AG.Line.pull_add]

lemma line_neg (hu : u.Allowed) :
    ∀ᶠ N in divFilter, (std f N).line (-u) = -(std f N).line u := by
  filter_upwards [standard hu] with N a
  dsimp only [std]
  rw [T.levelLine_neg a, AG.Line.pull_neg]

lemma sec_mem (hu : u.Allowed) (hv : v.Allowed) (t) :
    ∀ᶠ N in divFilter, (std f N).sec u v t ∈ ((std f N).line v - (std f N).line u).sects := by
  filter_upwards [standard hu, standard hv] with N a b
  dsimp only [std]
  rw [← AG.Line.pull_sub, ← T.levelLine_sub b a]
  exact AG.Line.comap_mem _ _ (T.levelSection_mem ..)

lemma secure (hn : Tendsto n H divFilter) :
    Secure (fun k => std f (n k)) H S :=
  fun _ _ _ hu hv _ => hn.eventually (sec_mem _ hu.1 hv.1 _)

variable {A : κ → W.LineAction X}

lemma evLinear [W.C.Linear KB] (hn : Tendsto n H divFilter) (h : ∀ k, (A k).Linear) :
    Pen.EvLinear H (fun k => (std f (n k)).eval S (A k)) (Pen.all S) := by
  constructor
  intro u _ c
  filter_upwards [hn.eventually divFilter.eventually_pos] with k hk
  dsimp only [eval, std]
  rw [sub_self, Algebra.algebraMap_eq_smul_one, map_smul, T.levelSection_one hk,
    ← Algebra.algebraMap_eq_smul_one, AlgHom.commutes, (h k).map_sca]

variable [T.Levels]

lemma evAct (hn : Tendsto n H divFilter) (h : ∀ k, (A k).Ex) :
    Pen.EvAct H (fun k => (std f (n k)).eval S (A k)) (Pen.all S) where
  map_one _ := by
    filter_upwards [hn.eventually divFilter.eventually_pos] with k hk
    dsimp only [eval, std]
    rw [sub_self, T.levelSection_one hk, map_one, (h k).map_one]
  map_add {u v s t} hu hv _ _ := by
    filter_upwards [hn.eventually (sec_mem f hu.1 hv.1 s),
      hn.eventually (sec_mem f hu.1 hv.1 t)] with k hs ht
    dsimp only [eval]
    rw [← (h k).map_add _ _ hs ht]
    simp only [std, map_add]
  map_comp hu hv hw hs ht := by
    filter_upwards [secure f hn hu hv hs, secure f hn hv hw ht,
      hn.eventually (T.eventually_level hs), hn.eventually (T.eventually_level ht)] with k a b s t
    dsimp only [eval]
    rw [(h k).map_comp _ _ _ a b]
    dsimp only [std]
    rw [← map_mul, ← T.levelSection_mul t s, sub_add_sub_cancel]

lemma evEx (hn : Tendsto n H divFilter) (h : ∀ k, (A k).Ex) :
    Pen.EvEx H (fun k => (std f (n k)).eval S (A k)) S (Pen.all S) where
  toEvAct := evAct f hn h
  domain := Pen.domain_all S
  exAt {u d _ _} hu _ step hp := by
    have hd := step.allowed
    filter_upwards [hn.eventually (line_add f hu.1 hd),
      hn.eventually (line_add f (hu.1.add hd) hd),
      hn.eventually (T.eventually_level hp.left), hn.eventually (T.eventually_level hp.right)]
      with k e e₂ s t
    dsimp only [Pen.ExAt, Pen.col, Pen.row, eval]
    rw [e₂, e]
    dsimp only [std]
    rw [add_sub_cancel_left, add_sub_cancel_left]
    apply (h k).shortExact
    · exact AG.Line.comap_mem _ _ (T.levelSection_mem ..)
    · exact AG.Line.comap_mem _ _ (T.levelSection_mem ..)
    · exact ((T.levelSection_bpf s t).mpr hp.bpf).comap _

end Stencil

namespace CalBase.Germ

open scoped Quaternion

lemma Good.tendsto {a : ℕ} {I : Type} [Fintype I] {Z Z' : Type*} [W.C.Linear KB]
    {c : CalBase W a I Z} {p : c.Germ κ} {r : κ → Z' → Z} {s : Z' → ℍ}
    (h : p.Good r H s) : Tendsto p.n H divFilter := by
  rintro _ ⟨N,hn,hu⟩
  exact (h.level N hn).mono fun k hk => hu _ (h.pos k) hk

end CalBase.Germ
end OAI.NumberTheory.BSD.RADCOM.C12
