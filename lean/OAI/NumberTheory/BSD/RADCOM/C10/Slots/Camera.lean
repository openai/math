module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Shutter
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.CollageTask
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.RankLaw
import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Focus
import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Album
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackStack
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Unzip
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.LinkTen
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.LinkTensor

/-!
# The camera

Word panels:
* word power of the target stack, then tensor-right by coefficient;
* push along inverse unzip;
* rows are stable, both for bundles and packs, by unzip isomorphism
  and tensor stability;
* evaluation formula follows since link respects both unzip and
  stack/box. So the collage evaluation formula in the source is
  preserved in the target.

The magazine for each word and exterior link is fixed: j (link
of program coefficient), word-powered and multiplied by exterior.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag

/-! ## Unzip, pack version

As in C03 Stack Unzip, with packs.
-/

section
variable {κ : Type} [UPTheory] {U : Ultrafilter κ} [FreeUl U] [Pack.Theory.{0}]
    {W V D : Coh} [W.Here] [V.Here] [D.Here] {F : W.Strong V} {L : Joint U V D}

theorem id_pack {P : Pack F L} {X} (h : P.base = X) : P.Isom P X.id :=
  h ▸ Pack.Isom.id P

theorem pack_inter (P Q R S : Pack F L) {a b c d}
    (ha : P.base = a) (hb : Q.base = b) (hc : R.base = c) (hd : S.base = d) :
    ((P*Q)*(R*S)).Isom ((P*R)*(Q*S)) (Ob.interchange a b c d) := by
  subst b c
  unfold Ob.interchange
  simpa only [mul_assoc] using ((id_pack ha).mul (.swap Q R)).mul (id_pack hd)

theorem unzip_pack {C : Type} {P Q : C → Pack F L} {X Y : C → D.G.Ob}
    (hp : ∀ i, (P i).base = X i) (hq : ∀ i, (Q i).base = Y i)
    (s : Finset C) :
    (s.ten (fun i => P i * Q i)).Isom (s.ten P * s.ten Q) (Ob.unzipTen s X Y) := by
  change (s.toList.ten (fun i => P i * Q i)).Isom
    (s.toList.ten P * s.toList.ten Q) (Ob.unzipWord s.toList X Y)
  induction s.toList with
  | nil =>
    simpa only [List.ten_nil, Ob.unzipWord_nil, mul_one] using (Pack.Isom.one (F := F) (L := L))
  | cons i l ih =>
    rw [Ob.unzipWord_cons, List.ten_cons, List.ten_cons, List.ten_cons]
    have ht : (l.ten P).base = l.ten X := by rw [Pack.base_list_ten, funext hp]
    have hu : (l.ten Q).base = l.ten Y := by rw [Pack.base_list_ten, funext hq]
    have hw : (P i * Q i).base = X i * Y i := by rw [Pack.base_mul, hp, hq]
    exact (pack_inter _ _ _ _ (hp i) (hq i) ht hu).comp ((id_pack hw).mul ih)

end

namespace Optic
open Finset

variable {A B : Sheet} [A.Tensor] [B.Tensor] {Ψ : A.Map B} [Ψ.Sym]

def pow (C : Type) [Fintype C] {X : Type*} [Monoid X] (x : X) :=
  univ.ten (fun _ : C => x)

variable (C : Type) [Fintype C]

theorem src_pow (e : Ψ.Link) : (pow C e).src = pow C e.src := Map.Link.src_ten ..
theorem tgt_pow (e : Ψ.Link) : (pow C e).tgt = pow C e.tgt := Map.Link.tgt_ten ..

theorem linked_pow {ι : Type} [Finite ι] {s : A.Stack ι} {t : B.Stack ι}
    {p : ι → Ψ.Link} {w : Ψ.Link} (h : Map.LinkedStack s t p w) :
    Map.LinkedStack (s.word C) (t.word C)
      (fun j => univ.ten (p ∘ j)) (pow C w) where
  part_src j := (Map.Link.src_ten ..).trans (ten_congr' fun i _ => h.part_src (j i))
  part_tgt j := (Map.Link.tgt_ten ..).trans (ten_congr' fun i _ => h.part_tgt (j i))
  src := (src_pow ..).trans (congrArg (pow C) h.src)
  tgt := (tgt_pow ..).trans (congrArg (pow C) h.tgt)
  arr_inc j := (Map.Link.arr_ten (fun i _ => h.inc_on (j i))).trans
    (ten_congr' fun i _ => h.arr_inc (j i))

def openZip (X J Y : A.Ob) : A.Arr :=
  Ob.unzipTen univ (fun _ : C => X) (fun _ => J) * Y.id

theorem zip_on (X J Y : A.Ob) :
    openZip C X J Y :ₒ pow C (X*J) * Y ⟶ pow C X * (pow C J * Y) := by
  rw [← mul_assoc]
  exact (Ob.unzipTen_on ..).mul (by wt)

theorem zip_iso (X J Y : A.Ob) : (openZip C X J Y).Iso := by
  unfold openZip
  wt

theorem zip_link_src (w j y : Ψ.Link) :
    openZip C w.src j.src y.src :ₒ (pow C (w*j) * y).src ⟶ (pow C w * (pow C j * y)).src := by
  simp only [Map.Link.src_mul, src_pow]
  exact zip_on ..

theorem arr_zip (w j y : Ψ.Link) :
    (pow C (w*j) * y).arr (pow C w * (pow C j * y)) (openZip C w.src j.src y.src) =
      openZip C w.tgt j.tgt y.tgt := by
  have ho : Ob.unzipTen univ (fun _ : C => w.src) (fun _ => j.src)
      :ₒ (pow C (w*j)).src ⟶ (pow C w * pow C j).src := by
    simp only [src_pow, Map.Link.src_mul]; exact Ob.unzipTen_on ..
  rw [← mul_assoc, openZip, Map.Link.arr_mul _ y _ y ho (show y.src.id :ₒ _ ⟶ _ from by wt), y.arr_id]
  exact congrArg (· * y.tgt.id) (Map.Link.arr_unzipTen (fun _ : C => w) (fun _ => j) univ)

theorem zip_back (X J Y : A.Ob) :
    (openZip C X J Y).inv :ₒ pow C X * (pow C J * Y) ⟶ pow C (X*J) * Y := by
  have := zip_on C X J Y
  have := zip_iso C X J Y
  wt

end Optic

open Optic
variable {κ : Type} [UPTheory] {U : Ultrafilter κ}
    {W V D : Coh} [W.Here] [V.Here] [D.Here] {G : QGroup}
    {F : W.Strong V} {L : Joint U V D} {ρ : CoreAction W G}
    {s : Kit} {Φ : s.N.Map D.G} [Φ.PP] [Φ.Sym]
    {ext : Φ.Link → Pack F L} {N : Rig F L ρ}
    {Ω : Samples} {g : Prog s Ω} {t : Telescope g.geo} {C : Type} [Fintype C]

-- Some private alignment lemmas use only a subpackage of the
-- hypotheses. Keep this variable section uniform.
section
set_option linter.unusedSectionVars false

theorem magazine (g : Prog s Ω) (C : Type) [Fintype C] (j y : Φ.Link) (hj : j.src = g.Cf) :
    ∃ z : Magazine g C y, z.link = pow C j * y := by
  have hs : (pow C j * y).src = g.Cf.letter C y.src := by
    rw [Map.Link.src_mul, src_pow, hj]; rfl
  generalize pow C j * y = p at hs ⊢
  cases p
  cases hs
  exact ⟨⟨_, ‹_›, _, ‹_›, ‹_›⟩, rfl⟩

-- Panel stack depends only on j,y. Push total via inverse unzip.
namespace Album
variable (a : Album G F L Φ g t)
variable (C)

def preStack (j y : Φ.Link) : D.G.Stack (C → a.q.I) :=
  (a.tgtStack.word C).tensorRight (pow C j.tgt * y.tgt)

def face (j y : Φ.Link) : D.G.Stack (C → a.q.I) :=
  (a.preStack C j y).push _ (openZip C a.link.tgt j.tgt y.tgt).inv
    (zip_back ..) (zip_iso ..).inv

theorem eval [Nonempty C]
    (j y : Φ.Link) (hj : j.src = g.Cf)
    (z : Magazine g C y) (hz : z.link = pow C j * y)
    (col : Collage a.islands) (T : g.Tpl C y.src) :
    (a.row ext j col).eval.atWord C y T =
      (a.face C j y).box (fun k => (a.pixel col k).yield z.link T) := by
  let T' := T.lift (t.step.pe.repeat C)
  have hr : (a.row ext j col).eval.atWord C y T =
      (pow C (a.link*j)*y).cut (col.eval T') :=
    dite_eq_left (inferInstance : Nonempty C)
  have hu : a.islands.unzip C y.src = openZip C a.link.src j.src y.src := by
    rw [hj]; rfl
  rw [hr, Collage.eval, hu,
    Map.Link.cut_comap _ _ _ (zip_link_src ..), arr_zip, face,
    Stack.push_box, (zip_iso ..).map_inv]
  have ht : z.link.tgt = pow C j.tgt * y.tgt := by rw [hz, Map.Link.tgt_mul, tgt_pow]
  rw [← hz]
  exact congrArg _ (((linked_pow C a.linked).tensorRight_of z.link rfl ht).cut_box
    (fun k => col.read k T'))

end Album

variable [FreeUl U] [Pack.Theory.{0}]

theorem extTen (he : ExtLaw ext) (x : C → Φ.Link) :
    (ext (Finset.univ.ten x)).Same (Finset.univ.ten (ext ∘ x)) := by
  let l := (Finset.univ (α := C)).toList
  change (ext (l.ten x)).Same (l.ten (ext ∘ x))
  induction l with
  | nil => simpa only [List.ten_nil] using he.one
  | cons i l ih =>
    rw [List.ten_cons, List.ten_cons]
    exact (he.mul _ _).trans (Pack.Same.mul (.refl _) ih)

namespace Album

variable {a : Album G F L Φ g t}

theorem panels (he : ExtLaw ext) {lens : Lens ext N}
    (ha : a.Good ext N) {col : Collage a.islands} (hp : a.Prints lens col)
    [Nonempty C] (j y : Φ.Link) (hj : j.src = g.Cf)
    (z : Magazine g C y) (hz : z.link = pow C j * y) :
    Nonempty (Panel lens t (a.row ext j col) z) := by
  have hext : (ext z.link).Same (pow C (ext j) * ext y) := by
    rw [hz]
    exact (he.mul ..).trans ((extTen he (fun _ : C => j)).mul (.refl _))
  have hbase : (pow C (ext j) * ext y).base = pow C j.tgt * y.tgt := by
    rw [← hext.base, he.base, hz, Map.Link.tgt_mul, tgt_pow]
  refine ⟨⟨a.pixel col, hp.lit, fun _ => rfl, hp.mass,
    a.face C j y, ?_, ?_, ?_, a.eval C j y hj z hz col⟩⟩
  · intro c
    have htgt : (pow C (ext j) * ext y).tgt = pow C (ext j).tgt * (ext y).tgt := by
      rw [Pack.tgt_mul]; unfold pow; rw [Pack.tgt_ten]
    have hf : D.Form (pow C (ext j).tgt * (ext y).tgt) (pow C j.tgt * y.tgt) := by
      rw [← htgt]; exact ⟨Pack.bundle _, hbase⟩
    rw [hext.eq, htgt]
    have st := (D.stable_tensors (fun i => ha.stable (c i))).tensorRight hf
    apply st.push
    have hex (j) : D.Form (ext j).tgt j.tgt := ⟨Pack.bundle _, he.base j⟩
    rw [← mul_assoc]
    simp only [row, Realize.letterObj, Realize.wordObj, bulb_obj]
    exact ((Coh.isom_unzipTen_univ (fun i => (ha.stable (c i)).toForm)
      (fun _ => hex j)).mul (hex y).isom_id).inv
  · intro c
    have st := (Pack.stable_tensors (fun i => ha.packed (c i))).tensorRight hbase
    refine (st.push ?_).congr
      (fun _ => (Pack.Same.refl _).mul hext.symm) (.refl _)
    rw [← mul_assoc]
    simp only [row, Realize.letterPack, Realize.wordPack, bulb_pack]
    exact ((unzip_pack (fun i => (ha.packed (c i)).total)
      (fun _ => he.base j) Finset.univ).mul (id_pack (he.base y))).inv
  · intro k
    exact (Pack.Same.ten_univ (fun i => ha.blank (k i))).trans
      (extTen he (a.e ∘ k)).symm

end Album
end

public theorem Lens.camera
    [BareTheory.{0}] [Inking] [HasCollages]
    [s.RankLaw] [s.AtomLaw] [s.PPLaw] [s.PPRank]
    [FreeUl U] [F.Here] [Shifted L] [ρ.Optimal]
    [Φ.Total] [Φ.LengthPreserving]
    (lens : Lens ext N) (g : Prog s Ω) :
    Nonempty (Camera lens g) := by
  obtain ⟨t⟩ := Telescope.nonempty g.geo
  choose a hm ha col hp using lens.album g t
  let j := Φ.link g.Cf
  have hj : j.src = g.Cf := Φ.src_link (Φ.dom_all _)
  refine ⟨⟨fun k => (a k).row ext j (col k), hm,
    fun k => (ha k).letter lens.exterior j hj (hp k).nat, t, ?_⟩⟩
  intro C _ _ y
  obtain ⟨z,hz⟩ := magazine g C j y hj
  exact ⟨z, fun k => Album.panels lens.exterior (ha k) (hp k) j y hj z hz⟩

end OAI.NumberTheory.BSD.RADCOM.C10
