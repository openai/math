module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.Plucker
import OAI.NumberTheory.Transcendence.Groups.RSys.RegularBlock
import OAI.NumberTheory.Transcendence.Groups.RSys.BlockMap

/-!
# Plucker FlagLine from any stage with algebraic CM flags
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set OAI.NumberTheory.Transcendence.MumfordTate OAI.NumberTheory.Transcendence.MumfordTate.Spec PurePeriod TPower

namespace Plucker
variable (s : PureDomain)

abbrev Idx := ↥(Icc (-(s.B.L:ℤ)) (s.B.L+1))

-- Compare OAI.NumberTheory.Transcendence.MumfordTate.Spec.M.Corner.fil_clip (private).
lemma sample (p) : ∃ i : Idx s, s.F s.o i.val = s.F s.o p := by
  have b := s.pure_F s.o
  rcases le_total p (-(s.B.L:ℤ)) with h|h
  · exact ⟨⟨_,left_mem_Icc.mpr (by omega)⟩, (b.anti h).antisymm (by rw [b.top]; exact le_top)⟩
  rcases le_total (s.B.L+1:ℤ) p with hp|hp
  · exact ⟨⟨_,right_mem_Icc.mpr (by omega)⟩,
      ((b.anti hp).antisymm (by rw [b.bot]; exact bot_le)).symm⟩
  exact ⟨⟨p,h,hp⟩,rfl⟩

abbrev Hub := Σ _i : Idx s, s.n

def wheel : Mat s.n →* Mat (Hub s) where
  toFun A := blockDiagonal' fun _ => A
  map_one' := blockDiagonal'_one
  map_mul' A B := blockDiagonal'_mul (fun _ => A) (fun _ => B)

def thread (F : Filtration s.n) : Submodule ℂ (Hub s → ℂ) where
  carrier := {v | ∀ i : Idx s, (v ∘ (fun j => (⟨i,j⟩ : Hub s))) ∈ F i.val}
  zero_mem' _ := zero_mem _
  add_mem' hv hw i := add_mem (hv i) (hw i)
  smul_mem' c _ hv i := (F i.val).smul_mem c (hv i)

lemma thread_push (F) (A) :
    thread s (push A F) = (thread s F).map (wheel s A).mulVecLin := by
  apply le_antisymm
  · intro v hv
    choose w hw e using fun i => Submodule.mem_map.mp (hv i)
    refine ⟨fun p => w p.1 p.2,hw,funext ?_⟩
    rintro ⟨i,j⟩
    exact (blockDiagonal'_mulVec ..).trans (congrFun (e i) j)
  · rintro _ ⟨v,hv,rfl⟩ i
    exact ⟨_,hv i,(funext (blockDiagonal'_mulVec (fun _ => A) v i)).symm⟩

def pull (i : Idx s) : Matrix s.n (Hub s) ℂ :=
  (1 : Mat (Hub s)).submatrix ((fun j => (⟨i,j⟩ : Hub s))) (Equiv.refl _)

lemma pull_thread (F) (i) :
    (thread s F).map (pull s i).mulVecLin = F i.val := by
  have e v : (pull s i).mulVecLin v = v ∘ (fun j => (⟨i,j⟩ : Hub s)) := by
    rw [mulVecLin_apply,pull,submatrix_mulVec_equiv,one_mulVec]; rfl
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v,hv,rfl⟩
    rw [e]; exact hv i
  · intro v hv
    let f (j : Idx s) := if j = i then v else 0
    refine ⟨fun p => f p.1 p.2,fun j => ?_, (e _).trans (show f i = v from ite_eq_left rfl)⟩
    show f j ∈ _
    by_cases h : j = i
    · rw [h]; exact (show f i = v from ite_eq_left rfl).symm ▸ hv
    · simp [f,h]

lemma lamp (hr : ∀ x ∈ s.cm, ∀ p, DefinedOver qbar (SetLike.coe (s.F x p))) :
    ∃ L : FlagLine s, ∀ A, L.R Aᴴ = (L.R A)ᴴ := by
  let d := Fin (Module.finrank ℂ (thread s (s.F s.o)))
  have r : Regular (wheel s) :=
    Regular.matrix_blockDiagonal' (A := fun _ => id) fun _ => regular_id
  have q : EquivariantOver qbar (wheel s) :=
    fun σ _ A => blockDiagonal'_map (fun _ => A) σ (map_zero σ)
  have h (c : ℂ) A : wheel s (c • A) = c • wheel s A :=
    blockDiagonal'_smul c (fun _ => A)
  have cm (x) (hx : x ∈ s.cm) : DefinedOver qbar (SetLike.coe (thread s (s.F x))) :=
    fun σ e _ hv i => hr x hx _ σ e (hv i)
  refine ⟨{
    m := d → Hub s
    R := (mount d).comp (wheel s)
    regular := (regular_mount d).comp r
    rational := (rational_mount d).comp q
    homogeneous := ⟨_,fun c A => (congrArg (tmat d) (h c A)).trans (tmat_smul ..)⟩
    flagSpace F := alt d (thread s F)
    rank := (alt_dims _ rfl).1
    cm x hx := alt_rat _ (cm x hx)
    push A _ := (congrArg (alt d) (thread_push ..)).trans (alt_map ..)
    code := ?code
  },fun A => ?star⟩
  case star =>
    have st : wheel s Aᴴ = (wheel s A)ᴴ :=
      (blockDiagonal'_conjTranspose (fun _ => A)).symm
    exact (congrArg (tmat d) st).trans (tmat_conjTranspose _)
  case code =>
    intro p
    obtain ⟨i,ei⟩ := sample s p
    have a : IsRationalPoint qbar (pull s i) := isRationalPoint_one.submatrix _ _
    refine ⟨range fun t => pull s i * needle t,?_,?_⟩
    · rintro _ ⟨t,rfl⟩; exact a.mat_mul (needle_rat t)
    intro A hA F v hv n
    have dim : Module.finrank ℂ (thread s F) = Module.finrank ℂ (thread s (s.F s.o)) := by
      unfold F
      rw [thread_push]
      exact finrank_push (hA.map (wheel s)) (fun _ => _) 0
    have ip : F i.val = F p := congrArg (Submodule.map A.mulVecLin) ei
    rw [← ip, ← pull_thread s F i, ← (alt_dims _ dim).2 v hv n, Submodule.map_span]
    simp only [← range_comp, Function.comp_def, mulVecLin_apply, mulVec_mulVec]
    rfl
