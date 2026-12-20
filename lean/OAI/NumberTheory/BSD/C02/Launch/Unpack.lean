module

public import OAI.NumberTheory.BSD.C02.Launch.RawLaunch
public import OAI.NumberTheory.BSD.C02.Launch.Lift
public import OAI.NumberTheory.BSD.Cat.Sq
import OAI.NumberTheory.BSD.Cat.Mat.Biproduct
import OAI.NumberTheory.BSD.Cat.CutPi
import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.Cat.IsoCut
import OAI.NumberTheory.BSD.Cat.Mat.Scalars

/-!
# From arrays to bare registers

Extract the bare monoidal functor and the canonical direct-sum
identification of array objects. Transport the array realization
data along them.

Specifically, use singleton arrays in the seed to model bare
registers, always at weight one. Monoidality follows by composing
through the seed: gate relations checked at the level of
inclusions. The tensorator here is just an instance (one slot) of
splitting a trailing bare register out of an array, see `pair`.
Crucially after packing (`pack`, the canonical direct-sum iso), this
splitting commutes with each evaluation (`get_sq`/`pair_sq`).

The realization on bare cuts is obtained by regarding these as
singleton-array cuts. To transfer tensor cylinder compatibility,
`absorb_cut` takes care of the singleton spacer, and we work through
a gate (identity!) between weights 1 and 1 × 1, which simplifies
dependent types.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02.Unpack
open HeckeWeil AR G Mosaic Shape LaunchPad ShaFiniteness.Stage.Obj
open ShaFiniteness.Stage (Sq)

variable {F : Frame} {a b c a' b' : F} {G : ShaFiniteness.Stage} {I J : Slots}

abbrev atom (a : F) : Atom F := ⟨a, 1, one_pos⟩
abbrev reg (a : F) := one (atom a)
abbrev row (I : Slots) (a : F) := array I (atom a)
abbrev mv (g : a ⟶ᵍ b) : Atom.Move (atom a) (atom b) := ⟨g, rfl⟩

def wire (g : a ⟶ᵍ b) : Inc (reg a) (reg b) :=
  ⟨.refl _, fun _ => mv g⟩

def split (I : Slots) (a b : F) : Inc (row I (a ▣ b)) ((row I a).box (reg b)) :=
  ⟨(drop I).symm.toEmbedding, fun _ => ⟨F.id _, (mul_one _).symm⟩⟩

variable (M : (seed F).Model G) {x y z w : Shape F}

abbrev obj (a : F) := M.obj (reg a)
def gate (g : a ⟶ᵍ b) : obj M a ≅ₒ obj M b :=
  M.mapIso ((wire g).iso (fun j => ⟨j, rfl⟩))

def mapAdd : Shape.Hom x y →+ M.obj x ⟶ₒ M.obj y := M.mapHom

lemma map_sum' {ι : Type} [Fintype ι] (f : ι → Shape.Hom x y) :
    M.map (∑ i, f i) = ∑ i, M.map (f i) :=
  map_sum (mapAdd M) _ _

lemma map_seq (f : Shape.Hom x y) (g : Shape.Hom y z) :
    M.map (seq f g) = M.map g ∘ₒ M.map f := M.map_comp g f
lemma map_id (x : Shape F) : M.map (identity x) = (M.obj x).id := M.map_id x

lemma map_sq {l : Shape.Hom x z} {r : Shape.Hom y w}
    {t : Shape.Hom x y} {b : Shape.Hom z w} (h : seq t r = seq l b) :
    Sq (M.map l) (M.map r) (M.map t) (M.map b) :=
  ⟨by rw [← map_seq, h, map_seq]⟩

lemma map_sq_inc (l : Inc x z) (r : Inc y w) (t : Inc x y) (b : Inc z w)
    (h : t.trans r = l.trans b) :
    Sq (M.map l.hom) (M.map r.hom) (M.map t.hom) (M.map b.hom) :=
  map_sq M (by rw [← Inc.hom_trans, h, Inc.hom_trans])

lemma gate_id (a : F) : (gate M (F.id a)).hom = (obj M a).id := M.map_id _

lemma gate_seq (g : a ⟶ᵍ b) (h : b ⟶ᵍ c) :
    (gate M (g ≫ᵍ h)).hom = (gate M h).hom ∘ₒ (gate M g).hom := by
  change M.map ((wire g).trans (wire h)).hom = _
  rw [Inc.hom_trans, map_seq]
  rfl

section Monoidal
variable [G.Tensor] [M.Monoidal]

def pair (I : Slots) (a b : F) :
    M.obj (row I (a ▣ b)) ≅ₒ M.obj (row I a) ⊗ₒ obj M b :=
  (M.mapIso ((split I a b).iso (fun j => ⟨j.1, rfl⟩))).trans (M.tensIso _ _)

abbrev tens (a b : F) : obj M (a ▣ b) ≅ₒ obj M a ⊗ₒ obj M b :=
  pair M nil a b

lemma sq_cross (f : Shape.Hom x y) (g : Shape.Hom z w) :
    Sq (M.tensIso x z).hom (M.tensIso y w).hom (M.map (cross f g)) (M.map f ⊗ₕ M.map g) :=
  ⟨M.tensIso_nat f g⟩

lemma naturality (f : a ⟶ᵍ a') (g : b ⟶ᵍ b') :
    (tens M a' b').hom ∘ₒ (gate M (f ⊠ᵍ g)).hom =
      (gate M f).hom ⊗ₕ (gate M g).hom ∘ₒ (tens M a b).hom := by
  have h := map_sq_inc M (split nil a b) (split nil a' b') (wire (f ⊠ᵍ g))
    ((wire f).box (wire g)) (by
      refine Inc.via_gate (fun _ => rfl) (fun _ => ?_)
      change (f ⊠ᵍ g) ≫ᵍ F.id _ = F.id _ ≫ᵍ (f ⊠ᵍ g)
      simp)
  rw [Inc.hom_box] at h
  exact (h.vert (sq_cross M _ _)).w

open ShaFiniteness.AddSeed.Model

lemma sq_braid (x y : Shape F) :
    Sq (M.tensIso x y).hom (M.tensIso y x).hom
      (M.map (Inc.braid x y).hom) ((M.obj x).braid (M.obj y)).hom :=
  ⟨Monoidal.braid (F := M) x y⟩

lemma swap (a b : F) :
    (tens M b a).hom ∘ₒ (gate M (F.swap a b)).hom =
      ((obj M a).braid (obj M b)).hom ∘ₒ (tens M a b).hom := by
  have h := map_sq_inc M (split nil a b) (split nil b a) (wire (F.swap a b))
    (Inc.braid _ _) (by
      refine Inc.via_gate (fun _ => rfl) (fun _ => ?_)
      change F.swap a b ≫ᵍ F.id _ = F.id _ ≫ᵍ F.swap a b
      simp)
  exact (h.vert (sq_braid M _ _)).w

lemma unitor (a : F) :
    (gate M (F.unitor a)).hom =
      (obj M a).unitRight.hom ∘ₒ (obj M a).id ⊗ₕ M.unitIso.hom ∘ₒ (tens M a F.unit).hom := by
  have h : wire (F.unitor a) = (split nil a F.unit).trans (Inc.rightUnit _) := by
    refine Inc.via_gate (fun _ => rfl) (fun _ => ?_)
    change F.unitor a = F.id _ ≫ᵍ F.unitor a
    simp
  change M.map (wire _).hom = _
  erw [h, Inc.hom_trans, map_seq]
  exact congrArg (· ∘ₒ M.map (split nil a F.unit).hom)
    (Monoidal.unitRight (F := M) (reg a))

lemma sq_assoc (x y z : Shape F) :
    Sq ((M.tensIso x y).hom ⊗ₕ (M.obj z).id ∘ₒ (M.tensIso _ _).hom)
      ((M.obj x).id ⊗ₕ (M.tensIso y z).hom ∘ₒ (M.tensIso _ _).hom)
      (M.map (Inc.assoc x y z).hom) ((M.obj x).assoc (M.obj y) (M.obj z)).hom :=
  ⟨Monoidal.assoc (F := M) x y z⟩

lemma assoc (a b c : F) :
    (obj M a).id ⊗ₕ (tens M b c).hom ∘ₒ (tens M a (b ▣ c)).hom ∘ₒ (gate M (F.assoc a b c)).hom =
      ((obj M a).assoc (obj M b) (obj M c)).hom ∘ₒ
        (tens M a b).hom ⊗ₕ (obj M c).id ∘ₒ (tens M (a ▣ b) c).hom := by
  have h := map_sq_inc M
    ((split nil (a ▣ b) c).trans ((split nil a b).box (.id _)))
    ((split nil a (b ▣ c)).trans ((Inc.id _).box (split nil b c)))
    (wire (F.assoc a b c)) (Inc.assoc ..) (by
      refine Inc.via_gate (fun _ => rfl) (fun _ => ?_)
      change F.assoc a b c ≫ᵍ F.id _ ≫ᵍ F.id a ⊠ᵍ F.id (b ▣ c) =
        (F.id _ ≫ᵍ F.id (a ▣ b) ⊠ᵍ F.id c) ≫ᵍ F.assoc a b c
      simp)
  have i := h.vert (sq_assoc M ..)
  simp only [Inc.hom_trans, Inc.hom_box, Inc.hom_id, map_seq, Hom.assoc,
    (sq_cross M _ _).w_assoc, map_id, Hom.tens_comp_tens_assoc, Hom.comp_id] at i
  exact i.w

end Monoidal

/-! ## Pack the slots -/

def get (I : Slots) (a : F) (i : I) : Shape.Hom (row I a) (reg a) :=
  elementary i () (.refl _)
def put (I : Slots) (a : F) (i : I) : Shape.Hom (reg a) (row I a) :=
  elementary () i (.refl _)

lemma send_reg (f : (reg a).I → y.I) (u : ∀ i, Atom.Move (reg a i) (y (f i))) :
    send f u = elementary () (f ()) (u ()) := by
  unfold send
  rw [Finset.sum_eq_single (show (reg a).I from ())]
  · intro i _ h; exact (h rfl).elim
  · simp

lemma id_reg (a : F) :
    identity (reg a) = elementary () () (.refl _) :=
  send_reg (a := a) (y := reg a) id _

lemma total (I : Slots) (a : F) :
    ∑ i : I, M.map (put I a i) ∘ₒ M.map (get I a i) = (M.obj (row I a)).id := by
  simp_rw [← map_seq, put, get, seq_elementary, Atom.Move.refl_trans]
  rw [← map_id, ← map_sum']
  rfl

lemma put_ext {Y : G.Obj} {f g : M.obj (row I a) ⟶ₒ Y}
    (h : ∀ i, f ∘ₒ M.map (put I a i) = g ∘ₒ M.map (put I a i)) : f = g := by
  rw [← Hom.comp_id f, ← Hom.comp_id g, ← total]
  simp only [Hom.comp_sum, ← Hom.assoc, h]

def packHom (I : Slots) (a : F) : M.obj (row I a) ⟶ₒ G.copies I (obj M a) :=
  Hom.pi fun i => M.map (get I a i)

lemma pack_put [DecidableEq I.idx] (a : F) (i : I) :
    packHom M I a ∘ₒ M.map (put I a i) = single (fun _ => obj M a) i := by
  apply Hom.pi_ext
  intro j
  rw [packHom, ← Hom.assoc, Hom.eval_pi, ← map_seq, put, get]
  rcases eq_or_ne j i with rfl | h
  · rw [eval_single, seq_elementary, Atom.Move.refl_trans, ← id_reg, map_id]
  · rw [eval_single_of_ne _ h, seq_elementary_ne _ _ h.symm]
    exact M.map_zero

def pack (I : Slots) (a : F) : M.obj (row I a) ≅ₒ G.copies I (obj M a) :=
  ⟨packHom M I a, by
    classical
    let g : G.copies I (obj M a) ⟶ₒ M.obj (row I a) :=
      Hom.descPi fun i => M.map (put I a i)
    have l : g ∘ₒ packHom M I a = (M.obj (row I a)).id := by
      rw [packHom, Hom.descPi_pi]
      exact total M I a
    have r : packHom M I a ∘ₒ g = (G.copies I (obj M a)).id := by
      apply Hom.pi_coext
      intro i
      rw [Hom.assoc, Hom.descPi_comp_single, pack_put, Hom.id_comp]
    exact ⟨Function.LeftInverse.injective (g := g) (DFunLike.congr_fun l),
      fun x => ⟨g x, DFunLike.congr_fun r x⟩⟩⟩

lemma pack_put' [DecidableEq I.idx] (a : F) (i : I) :
    (pack M I a).hom ∘ₒ M.map (put I a i) = single (fun _ => obj M a) i :=
  pack_put M a i

lemma eval_pack (a : F) (i : I) :
    eval _ i ∘ₒ (pack M I a).hom = M.map (get I a i) := rfl

lemma send_sq [DecidableEq I.idx] [DecidableEq J.idx] (f : I → J) (u : I → (a ⟶ᵍ b))
    (m : G.copies I (obj M a) ⟶ₒ G.copies J (obj M b))
    (h : ∀ i, m ∘ₒ single _ i = single (fun _ => obj M b) (f i) ∘ₒ (gate M (u i)).hom) :
    Sq (pack M I a).hom (pack M J b).hom (M.map (send f (fun i => mv (u i)))) m := by
  constructor
  apply put_ext M; intro i
  have e : seq (put I a i) (send f (fun i => mv (u i))) =
      seq (wire (u i)).hom (put J b (f i)) := by
    rw [put, elementary_send, Inc.hom, send_reg, put, seq_elementary,
      Atom.Move.refl_trans, Atom.Move.trans_refl]
    rfl
  rw [Hom.assoc, Hom.assoc, pack_put', h, ← map_seq, e, map_seq, ← Hom.assoc, pack_put']
  rfl

lemma perm_sq (a : F) (e : I ≃ J) :
    Sq (pack M I a).hom (pack M J a).hom
      (M.map (send e (fun _ => .refl (atom a)))) (Hom.pi fun j => eval _ (e.symm j)) := by
  classical
  refine send_sq M e (fun _ => F.id a) _ (fun i => ?_)
  rw [gate_id, Hom.comp_id]
  apply Hom.pi_ext; intro j
  obtain ⟨j, rfl⟩ := e.surjective j
  rw [← Hom.assoc, Hom.eval_pi, e.symm_apply_apply]
  rcases eq_or_ne j i with rfl | ne
  · rw [eval_single, eval_single]
  · rw [eval_single_of_ne _ ne, eval_single_of_ne _ (e.injective.ne ne)]

lemma ctrl_sq (u : I → (a ⟶ᵍ b)) :
    Sq (pack M I a).hom (pack M I b).hom
      (M.map (send (fun i => i) (fun i => mv (u i))))
      (Hom.piMap fun i => (gate M (u i)).hom) := by
  classical
  exact send_sq M _ u _ (fun i => Hom.piMap_single _ i)

def flatten (I J : Slots) (Y : G.Obj) :
    G.copies I (G.copies J Y) ⟶ₒ G.copies (I.prod J) Y :=
  Hom.pi fun ij => eval _ ij.2 ∘ₒ eval _ ij.1

lemma block_sq [DecidableEq I.idx] (a : F) (i : I) :
    Sq (pack M J a).hom (pack M (I.prod J) a).hom
      (M.map (send (fun j => (i,j)) (fun _ => .refl (atom a))))
      (flatten I J _ ∘ₒ single (fun _ => G.copies J (obj M a)) i) := by
  classical
  refine send_sq (I := J) (J := I.prod J) M (fun j => (i,j)) (fun _ => F.id a) _ (fun j => ?_)
  rw [gate_id, Hom.comp_id]
  ext
  funext ⟨i',j'⟩
  rcases eq_or_ne i' i with rfl|h
  · rcases eq_or_ne j' j with rfl|h
    · simp [flatten]
    · have ne : (i', j') ≠ (i',j) := fun e => h (congrArg Prod.snd e)
      simp [flatten, h, ne]
  · have ne : (i', j') ≠ (i,j) := fun e => h (congrArg Prod.fst e)
    simp [flatten, h, ne]
    rfl

section
variable [G.Tensor] [M.Monoidal]

lemma get_sq (I : Slots) (a b : F) (i : I) :
    Sq (pair M I a b).hom (tens M a b).hom
      (M.map (get I (a ▣ b) i)) (M.map (get I a i) ⊗ₕ (obj M b).id) := by
  have e : seq (get I (a ▣ b) i) (split nil a b).hom =
      seq (split I a b).hom (cross (get I a i) (identity (reg b))) := by
    rw [get, get, id_reg, cross_elementary, Atom.Move.par_refl]
    exact Inc.slide (e := split I a b) (e' := split nil a b) i () _ (.refl _) rfl
  have h := (map_sq M e).vert (sq_cross M _ _)
  rw [map_id] at h
  exact h

lemma pair_sq (I : Slots) (a b : F) :
    Sq ((pack M I a).hom ⊗ₕ (obj M b).id) (pack M I (a ▣ b)).hom
      (pair M I a b).symm.hom
      (Hom.pi fun i => (tens M a b).symm.hom ∘ₒ eval _ i ⊗ₕ (obj M b).id) := by
  constructor
  apply Hom.pi_ext; intro i
  rw [← Hom.assoc, eval_pack, ← Hom.assoc, Hom.eval_pi, Hom.assoc, Hom.tens_comp_tens,
    Hom.comp_id, eval_pack]
  exact (get_sq M I a b i).vinv.w.symm

end

/-! ## Pixels -/

lemma map_fsup {Y Z : G.Obj} (f : Y ⟶ₒ Z) {ι : Type} (s : Finset ι) (u : ι → Y.Cut) :
    f.map (s.sup u) = s.sup fun i => f.map (u i) := by
  apply eq_of_forall_ge_iff
  intro W
  rw [f.gc, Finset.sup_le_iff, Finset.sup_le_iff]
  exact forall_congr' fun _ => forall_congr' fun _ => (f.gc ..).symm

section
variable [G.Tensor] {P : Type} {ν : P → ℝ} {S : Stage ν} {M : (seed S.F).Model G}
    [M.Monoidal] (L : ArrayLaunch S M)

def gen (a : S.F) : Pixel S a (obj M a) :=
  (L.post nil (atom a)).pre (bare a)
def arr (a : S.F) (I : Slots) : Pixel S (S.F.copy I ▣ a) (G.copies I (obj M a)) :=
  (L.post I (atom a)).reindex (pack M I a)

lemma gen_act {a b : S.F} (g : a ⟶ᵍ b) (x) :
    gen L b (objAct g x) = (gate M g).hom.map (gen L a x) := by
  rw [gen, Pixel.pre_cut, bare_act]
  exact L.ctrl nil _ _ (fun _ => mv g) _

lemma arr_perm (a : S.F) (I J : Slots) (e : I ≃ J) (x) :
    arr L a J (objAct (S.F.perm I J e ⊠ᵍ S.F.id a) x) =
      (Hom.pi (fun j => eval _ (e.symm j))).map (arr L a I x) := by
  rw [arr, Pixel.reindex_cut, L.perm]
  exact (perm_sq M a e).w_map _

lemma arr_ctrl {a b : S.F} (I : Slots) (g : I → (a ⟶ᵍ b)) (x) :
    arr L b I (objAct (S.F.ctrl I g) x) =
      (Hom.piMap (fun i => (gate M (g i)).hom)).map (arr L a I x) := by
  rw [arr, Pixel.reindex_cut, L.ctrl I _ _ (fun i => mv (g i))]
  exact (ctrl_sq M g).w_map _

lemma arr_block (a : S.F) (I J : Slots) (x) :
    arr L a (I.prod J) (objAct (Win.fuse I J a) (objStack I x)) =
      (flatten I J _).map (Cut.pi fun i => arr L a J (x i)) := by
  classical
  rw [arr, Pixel.reindex_cut, L.block, Cut.pi_eq_sup, map_fsup, map_fsup]
  apply Finset.sup_congr rfl
  intro i _
  rw [← Hom.comp_map (flatten ..)]
  exact (block_sq M a i).w_map _

lemma eval_nil (a : S.F) (x) :
    (eval _ ()).map (arr L a nil ((bare a).cut x)) = gen L a x := by
  rw [arr, Pixel.reindex_cut, ← Hom.comp_map, eval_pack, get, ← id_reg, map_id, Hom.id_map]
  rfl

lemma arr_stack (a : S.F) (I : Slots) (x) :
    arr L a I (objStack I x) = Cut.pi (fun i => gen L a (x i)) := by
  rw [bare_stack, arr_perm, arr_block, ← Hom.comp_map]
  change (Hom.piMap (fun _ => eval _ ())).map _ = _
  rw [Cut.piMap_map_pi]
  simp only [eval_nil]

/-- Singleton rank normalization. -/
def tune (a b : F) : Atom.Move (atom (a ▣ b)) ((atom a).mul (atom b)) :=
  ⟨F.id _, (mul_one _).symm⟩

lemma wt_ctrl (I : Slots) (a b : S.F) (x) :
    L.post I ((atom a).mul (atom b)) x =
      (M.map (send (y := array I ((atom a).mul (atom b)))
        (x := row I (a ▣ b)) (fun i => i) (fun _ => tune a b))).map (L.post I (atom (a ▣ b)) x) := by
  have id : S.F.ctrl I (fun _ => (tune a b).g) = S.F.id _ := by
    apply S.F.faithful
    intro ω
    rw [Frame.forall_pack]
    intro i x
    obtain ⟨i,rfl⟩ := (S.F.write I ω).surjective i
    rw [S.F.eval_ctrl, Frame.eval_id]
    congr 2
    exact S.F.eval_id ..
  rw [← L.ctrl, id]
  congr 1
  exact ind_inj.mp (by simp)

lemma post_split (I : Slots) (a b : S.F) (x) :
    (M.map (split I a b).hom).map
      (L.post I (atom (a ▣ b)) (objAct (S.F.perm _ _ (drop I) ⊠ᵍ S.F.id _) x)) =
    L.post (I.prod nil) ((atom a).mul (atom b)) x := by
  rw [L.perm, ← Hom.comp_map, ← map_seq, Inc.hom, send_seq]
  simp only [Atom.Move.refl_trans]
  exact (wt_ctrl L _ a b x).symm

lemma post_cylR (a b : S.F) (I : Slots) (x) :
    L.post I (atom (a ▣ b)) (objAct (S.F.assoc _ _ _) (cylR x b)) =
      (pair M I a b).symm.hom.map (L.post I (atom a) x ⊗ₛ ⊤) := by
  rw [← absorb_cut, ← Iso.hom_map_eq_iff]
  have e : (pair M I a b).hom =
      (M.tensIso _ _).hom ∘ₒ M.map (split I a b).hom := rfl
  rw [e, Hom.comp_map, post_split, Iso.hom_map_eq_iff]
  exact L.cylR I nil (atom a) (atom b) x

lemma gen_cylR (a b : S.F) (x) :
    gen L (a ▣ b) (cylR x b) = (tens M a b).symm.hom.map (gen L a x ⊗ₛ ⊤) := by
  rw [gen, Pixel.pre_cut, bare_cylR]
  exact post_cylR L _ _ _ _

lemma arr_cylR (a b : S.F) (I : Slots) (x) :
    arr L (a ▣ b) I (objAct (S.F.assoc _ a b) (cylR x b)) =
      (Hom.pi (fun i => (tens M a b).symm.hom ∘ₒ eval _ i ⊗ₕ (obj M b).id)).map
        (arr L a I x ⊗ₛ ⊤) := by
  rw [arr, Pixel.reindex_cut, post_cylR, (pair_sq M _ _ _).w_map, Hom.map_tens, Hom.id_map]
  rfl

end

/-! ## Rationals -/

lemma seq_rational_get (a : F) (g : Matrix J I ℚ) (j : J) :
    seq (rational (atom a) g) (get J a j) = ∑ i : I, g j i • get I a i := by
  simp only [rational, get, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_eq_single j]
  · rw [seq_elementary, Atom.Move.refl_trans]
  · intro k _ h; rw [seq_elementary_ne _ _ h, smul_zero]
  · simp

lemma map_smul_rat [G.Rational] (q : ℚ) (f : Shape.Hom x y) :
    M.map (q • f) = G.rat.map _ q ∘ₒ M.map f :=
  letI := G.rat.homModule (M.obj x) (M.obj y)
  map_rat_smul (mapAdd M) q f

lemma rational_sq [G.Rational] (a : F) (g : Matrix J I ℚ) :
    Sq (pack M I a).hom (pack M J a).hom (M.map (rational (atom a) g))
      ((obj M a).matrix (G.rat.map _) g) := by
  constructor
  apply Hom.pi_ext
  intro j
  rw [← Hom.assoc, eval_pack, ← map_seq, seq_rational_get, map_sum']
  simp_rw [map_smul_rat]
  ext t
  rw [Hom.sum_apply, Hom.comp_apply, eval_apply, Hom.comp_apply, matrix_apply]
  rfl

variable [G.Tensor] {P : Type} {ν : P → ℝ} {S : Stage ν} {N : (seed S.F).Model G}
    [N.Monoidal] (L : ArrayLaunch S N)

lemma vol_one (L : ArrayLaunch S N) (a : Atom S.F) :
    (N.obj (one a)).vol = a.wt := by
  have c : Fintype.card nil = 1 := Fintype.card_unit
  simpa only [c, Nat.cast_one, one_mul] using L.vol_array nil a

/-- Bare and array realization from array data. -/
@[implicit_reducible] def base : LaunchBase S G where
  obj := obj N
  gate := gate N
  tens := tens N
  unit := N.unitIso
  gen := gen L
  arr := arr L
  vol_obj _ := vol_one L _
  gate_id := gate_id N
  gate_seq := gate_seq N
  naturality := naturality N
  assoc := assoc N
  swap := swap N
  unitor := unitor N
  gen_act := gen_act L
  gen_cylR := gen_cylR L
  arr_stack := arr_stack L
  arr_mix a I g x := by
    rw [arr, Pixel.reindex_cut, L.mix]
    exact (rational_sq N a _).w_map _
  arr_block := arr_block L
  arr_perm := arr_perm L
  arr_ctrl := arr_ctrl L
  arr_cylR := arr_cylR L

end OAI.NumberTheory.BSD.C02.Unpack
