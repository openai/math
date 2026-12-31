module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness.Frame
public import OAI.NumberTheory.Langlands.BlochKato.GCC.SameAPI
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Roof.Extend
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.FRep.Char
import OAI.NumberTheory.Langlands.URep.URepBasic

/-!
# Action on the kernel dual

Character formulation and open stabilizers. The normal retraction
tab acts trivially.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness

lemma char_eq {H : Type} [Group H] [TopologicalSpace H] (X Y : URep H)
    (e : X.rep.Iso Y.rep) (x : H) : X.char x = Y.char x := by
  rw [← X.char_rep, ← Y.char_rep, e.char]

lemma dual_ext {H : Type} [Group H] [TopologicalSpace H] (x y : UDual H)
    (h : ∀ k, x.char k = y.char k) : x = y := by
  rw [← x.iso_iff y, x.simple.semisimple.iso_iff_char_eq y.simple.semisimple,
    x.urep.char_rep, y.urep.char_rep]
  exact funext h

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {G : Roof Γ}

private lemma exists_act (g : G) (x : UDual G.ker) :
    ∃ y : UDual G.ker, ∀ h, y.char (ad g h) = x.char h := by
  let a := (ad g).symm
  let Y := pull x.urep ⟨a.toMonoidHom, a.continuous⟩
  have sm : Y.rep.Simple := x.simple.comp_of_surjective (f:=a.toMonoidHom) a.surjective
  let y : UDual G.ker := ⟨Y.cl, Y.cl_iso.simple.mpr sm⟩
  refine ⟨y, fun h => (char_eq _ _ Y.cl_iso _).trans ?_⟩
  change x.char ((ad g).symm (ad g h)) = _
  rw [ContinuousMulEquiv.symm_apply_apply]

@[no_expose] def act (g : G) (x : UDual G.ker) := (exists_act g x).choose

lemma act_char (g : G) (x : UDual G.ker) (h : G.ker) :
    (act g x).char (ad g h) = x.char h := (exists_act g x).choose_spec h

lemma act_eq (g : G) (x y : UDual G.ker) :
    act g x = y ↔ ∀ h, y.char (ad g h) = x.char h := by
  constructor
  · rintro rfl; exact act_char _ _
  · intro h
    apply dual_ext
    intro k
    obtain ⟨i, rfl⟩ := (ad g).surjective k
    rw [act_char, h]

lemma conjTo_act (g : G) (x : UDual G.ker) : ConjTo g x (act g x) :=
  fun h k e => by rw [show k = ad g h from Subtype.ext e, act_char]

lemma act_one (x : UDual G.ker) : act (1:G) x = x := by
  rw [act_eq]; intro h; rw [ad_one]

lemma act_mul (f g : G) (x : UDual G.ker) : act (f*g) x = act f (act g x) := by
  rw [act_eq]; intro h; rw [ad_mul, act_char, act_char]

lemma act_ker (g : G.ker) (x : UDual G.ker) : act (g:G) x = x := by
  rw [act_eq]
  intro h
  rw [ad_ker]
  exact x.urep.char_conj _ _

private def stab (x : UDual G.ker) : Subgroup G where
  carrier := {g | act g x = x}
  one_mem' := act_one x
  mul_mem' {f g} (hf : act f x = x) (hg : act g x = x) :=
    show act (f*g) x = x by rw [act_mul, hg, hf]
  inv_mem' {g} (h : act g x = x) := by
    change act g⁻¹ x = x
    simpa only [inv_mul_cancel, act_one, h] using (act_mul g⁻¹ g x).symm

@[no_expose] def stabilizer (x : UDual G.ker) : Subgroup Γ := (stab x).map G.π

lemma mem_stabilizer (x : UDual G.ker) (g : G) :
    G.π g ∈ stabilizer x ↔ act g x = x := by
  constructor
  · rintro ⟨h, k, e⟩
    let y : G.ker := ⟨h⁻¹*g, by simp [e]⟩
    rw [show g = h*y by simp [y], act_mul, act_ker]
    exact k
  · exact fun h => ⟨_, h, rfl⟩

lemma retract_ad (R : G.TabRetraction) (g : G.tab R.U) (h : G.ker) :
    ad (g:G) h = R.f g * h * (R.f g)⁻¹ := by
  have k := R.ret (ad (g:G) h) (g * kernelIn G R.U h * g⁻¹) rfl
  rw [map_mul, map_mul, map_inv, R.ret h (kernelIn G _ h) rfl] at k
  exact k.symm

lemma act_trivial (R : G.TabRetraction) (x : UDual G.ker) (g : G.tab R.U) :
    act (g:G) x = x := by
  rw [act_eq]
  intro h
  rw [retract_ad]
  exact x.urep.char_conj _ _

lemma retract_le (R : G.TabRetraction) (x : UDual G.ker) :
    R.U ≤ stabilizer x := by
  intro γ h
  obtain ⟨g, rfl⟩ := G.surjective γ
  exact (mem_stabilizer _ _).mpr (act_trivial R x ⟨g, h⟩)

variable [IsTopologicalGroup Γ] [T2Space Γ] [CompactSpace Γ]
    [TotallyDisconnectedSpace Γ] [IsLie G.ker]

lemma open_stabilizer (x : UDual G.ker) : IsOpen (stabilizer x : Set Γ) := by
  obtain ⟨R⟩ := G.retraction
  exact Subgroup.isOpen_mono (retract_le R x) R.isOpen

lemma local_act : IsLocallyConstant (act (G := G)) := by
  obtain ⟨R⟩ := G.retraction
  intro S
  rw [isOpen_iff_forall_mem_open]
  intro g hg
  refine ⟨{k | g⁻¹*k ∈ G.tab R.U}, ?_, (G.isOpen_tab R.isOpen).preimage
    (continuous_const.mul continuous_id'), by simp⟩
  intro k hk
  have : act k = act g := by
    funext x
    let v : G.tab R.U := ⟨_, hk⟩
    rw [show k = g*v by simp [v], act_mul, act_trivial]
  exact show act k ∈ S from this.symm ▸ (show act g ∈ S from hg)

end OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness
