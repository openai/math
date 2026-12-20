module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Window
import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Realize
import OAI.NumberTheory.BSD.RADCOM.Cat.ElCopy

/-!
# The interval model: inclusions and projections
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel.Realization
open Ob Arr

variable {C D : Sheet} (R : Realization C D)
variable {I J : Tile C} {x y : C.El}

lemma lift_id (e : I.X = J.X) (hi : I.hi ≤ J.hi) (lo : I.lo ≤ J.lo) :
    ∃ f, (f :ₒ R.obj I ⟶ R.obj J) ∧
      ∀ x ∈ I.hi, f (R.cls I x) = R.cls J x := by
  obtain ⟨f, hf, h⟩ := R.induces (.byId e hi lo)
  exact ⟨f, hf, fun x hx => by rw [h x hx, id_apply (I.bound hx)]⟩

lemma inclusion (e : I.X = J.X) (hi : I.hi ≤ J.hi) (lo : I.lo = J.lo) :
    ∃ f, (f :ₒ R.obj I ⟶ R.obj J) ∧ f.Mono ∧
      (∀ x ∈ I.hi, f (R.cls I x) = R.cls J x) ∧
      (∀ y, y ∈ f.im ↔ ∃ x ∈ I.hi, R.cls J x = y) := by
  obtain ⟨f, hf, h⟩ := R.lift_id e hi lo.le
  refine ⟨f, hf, ?_, h, fun y => ?_⟩
  · rw [mono_iff, hf.src]
    intro z hz
    obtain ⟨x, hx, rfl⟩ := R.surj _ hz
    rw [h _ hx, R.ker hx, R.ker (hi hx), lo]
    exact id
  · rw [mem_im, hf.src]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, hx, rfl⟩ := R.surj _ hz
      exact ⟨x, hx, (h _ hx).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, R.mem hx, h _ hx⟩

lemma projection (e : I.X = J.X) (hi : I.hi = J.hi) (lo : I.lo ≤ J.lo) :
    ∃ f, (f :ₒ R.obj I ⟶ R.obj J) ∧ f.Epi ∧
      (∀ x ∈ I.hi, f (R.cls I x) = R.cls J x) ∧
      (∀ y, y ∈ f.ker ↔ ∃ x ∈ J.lo, R.cls I x = y) := by
  obtain ⟨f, hf, h⟩ := R.lift_id e hi.le lo
  refine ⟨f, hf, ?_, h, fun y => ?_⟩
  · rw [epi_iff, hf.src, hf.tgt]
    intro z hz
    obtain ⟨x, hx, rfl⟩ := R.surj _ hz
    rw [← hi] at hx
    exact ⟨_, R.mem hx, h _ hx⟩
  · rw [mem_ker, hf.src]
    constructor
    · rintro ⟨hy, hy'⟩
      obtain ⟨x, hx, rfl⟩ := R.surj _ hy
      rw [h _ hx, R.ker (hi.le hx)] at hy'
      exact ⟨_, hy', rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' := hi.ge (J.led hx)
      exact ⟨R.mem hx', (h _ hx').trans ((R.ker (J.led hx)).mpr hx)⟩

include R

lemma restrict_and_quotient (A : D.Ob) (V : D.Cut) (hv : V ≤ A.full) :
    (∃ i : D.Arr, i.tgt = A ∧ i.Mono ∧ i.im = V) ∧
    (∃ p : D.Arr, p.src = A ∧ p.Epi ∧ p.ker = V) := by
  obtain ⟨I, rfl⟩ := R.bij.2 A
  obtain ⟨U, hu⟩ := R.pull I V
  have e₁ : I.lo ≤ U := by
    intro x hx
    rw [hu, (R.ker (I.led hx)).mpr hx]
    exact ⟨I.led hx, V.zero_mem⟩
  have e₂ : U ≤ I.hi := fun _ hx => ((hu _).mp hx).1
  have mem (y) : (∃ x ∈ U, R.cls I x = y) ↔ y ∈ V := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ((hu _).mp hx).2
    · intro hy
      obtain ⟨x, hx, rfl⟩ := R.surj _ (hv hy)
      exact ⟨x, (hu x).mpr ⟨hx, hy⟩, rfl⟩
  let K : Tile C := ⟨I.X, U, I.lo, e₁, e₂.trans I.bound⟩
  let Q : Tile C := ⟨I.X, I.hi, U, e₂, I.bound⟩
  obtain ⟨i, hi, hm, -, him⟩ := R.inclusion (I := K) (J := I) rfl e₂ rfl
  obtain ⟨p, hp, he, -, hker⟩ := R.projection (I := I) (J := Q) rfl rfl e₁
  exact ⟨⟨i, hi.tgt, hm, Cut.ext fun y => (him y).trans (mem y)⟩,
         ⟨p, hp.src, he, Cut.ext fun y => (hker y).trans (mem y)⟩⟩

lemma ab : Nonempty D.Ab := by
  choose i hit him hiv using fun A V h => (R.restrict_and_quotient A V h).1
  choose p hps hpe hpv using fun A V h => (R.restrict_and_quotient A V h).2
  exact ⟨@Ab.mk D ⟨i, hit, him, hiv⟩ ⟨p, hps, hpe, hpv⟩⟩

def ob (X : C.Ob) := R.obj (.all X)

lemma ob_plus (X Y : C.Ob) : R.ob (X ⊞ Y) = R.ob X ⊞ R.ob Y := by
  rw [ob, Tile.all_plus, R.plus]
  rfl

def el (X : C.Ob) : C.El →+ D.El where
  toFun x := R.cls (.all X) (X.id x)
  map_zero' := by
    rw [map_zero]
    exact (R.ker (Tile.all X).hi.zero_mem).mpr (Tile.all X).lo.zero_mem
  map_add' x y := by
    rw [map_add]
    exact R.add (I := .all X) (id_mem _ _) (id_mem _ _)

variable {X : C.Ob}

lemma el_mem (hx : x ∈ X.full) : R.el X x = R.cls (.all X) x :=
  congrArg _ (id_apply hx)

lemma el_inj (hx : x ∈ X.full) (hy : y ∈ X.full)
    (he : R.el X x = R.el X y) : x = y := by
  have hz : x - y ∈ (Tile.all X).hi := X.full.sub_mem hx hy
  have : R.el X (x - y) = 0 := by rw [map_sub, he, sub_self]
  rw [R.el_mem hz] at this
  exact sub_eq_zero.mp ((R.ker hz).mp this)

lemma adm {U} (hu : U ≤ X.full) : D.adm (U.sg.map (R.el X)) := by
  obtain ⟨i, -, -, -, e⟩ :=
    R.inclusion (I := .sub X U hu) (J := .all X) rfl hu rfl
  have eq : U.sg.map (R.el X) = i.im.sg := by
    apply AddSubgroup.ext
    intro y
    rw [Cut.mem_sg, e]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (R.el_mem (hu hx)).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, R.el_mem (hu hx)⟩
  exact eq.symm ▸ i.im.adm

lemma el_zip {Y : C.Ob} (hx : x ∈ X.full) (hy : y ∈ Y.full) :
    R.el (X ⊞ Y) (X.zip Y x y) =
      (R.ob X).zip (R.ob Y) (R.el X x) (R.el Y y) := by
  rw [R.el_mem hx, R.el_mem hy, R.el_mem (zip_mem ..), Tile.all_plus]
  exact R.zip (I := .all X) (J := .all Y) hx hy

def copy : ElCopy C D where
  ob := R.ob
  el := R.el
  split X Y := (R.ob X ⊞ R.ob Y).id
  el_mem h := (R.el_mem h).symm ▸ R.mem (I := .all _) h
  inj := R.el_inj
  surj {X _} hy := by
    obtain ⟨x, hx, rfl⟩ := R.surj (.all X) hy
    exact ⟨x, hx, R.el_mem hx⟩
  adm := R.adm
  on_split X Y := ⟨(R.ob_plus X Y).symm, rfl⟩
  iso_split _ _ := iso_id _
  zip hx hy := by rw [R.el_zip hx hy, id_apply (zip_mem ..)]

lemma embeds : R.copy.F.Embeds := by
  apply R.copy.embeds
  intro X V _
  obtain ⟨U, e⟩ := R.pull (.all X) V
  refine ⟨U, fun _ hx => ((e _).mp hx).1, fun x hx => ?_⟩
  change x ∈ U ↔ R.el X x ∈ V
  rw [e, R.el_mem hx, and_iff_right (show x ∈ (Tile.all X).hi from hx)]

lemma cut_rep {U} (hu : U ≤ X.full) (z) :
    z ∈ R.copy.F.cut U ↔ ∃ x ∈ U, R.cls (.all X) x = z := by
  rw [R.copy.F_mem_cut hu]
  exact exists_congr fun x => and_congr_right fun hx => by
    change R.el X x = z ↔ _
    rw [R.el_mem (hu hx)]

lemma window (I : Tile C) : ∃ A : Window R.copy.F I, A.obj = R.obj I := by
  let N := Tile.sub I.X I.hi I.bound
  obtain ⟨i, hi, hm, h, him⟩ :=
    R.inclusion (I := N) (J := .all I.X) rfl I.bound rfl
  obtain ⟨p, hp, he, -, hk⟩ :=
    R.projection (I := N) (J := I) rfl rfl bot_le
  have num : i.im = R.copy.F.cut I.hi :=
    Cut.ext fun z => (him z).trans (R.cut_rep I.bound z).symm
  have den : i.map p.ker = R.copy.F.cut I.lo := by
    apply Cut.ext
    intro z
    rw [mem_map, R.cut_rep I.low]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := (hk _).mp hy
      exact ⟨x, hx, (h x (I.led hx)).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, (hk _).mpr ⟨x, hx, rfl⟩, h x (I.led hx)⟩
  exact ⟨{ toSlice := ⟨_, _, _, i, p⟩
           dom := Map.Total.all _
           valid := ⟨hi, hp, hm, he⟩
           eq_host := rfl
           eq_hi := num
           eq_lo := den }, rfl⟩

lemma book : Nonempty (Book R.copy.F) := by
  obtain ⟨f, hf, e⟩ :=
    choose_fixed (fun I (A : Window R.copy.F I) => A.obj = R.obj I) Tile.all_injective
      (fun X => Window.full R.copy.F X (Map.Total.all _)) (fun _ => rfl) R.window
  have hb : Function.Bijective (fun I => (f I).obj) := by
    rw [show (fun I => (f I).obj) = R.obj from funext hf]
    exact R.bij
  exact ⟨⟨f, hb, e⟩⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel.Realization

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel

/-- Interval model with a book of windows. -/
public theorem exists_book (C : Sheet) :
    ∃ (D : Sheet) (_ : D.Ab) (j : C.Map D) (_ : j.Total) (_ : j.PP),
      j.Embeds ∧ j.StrictAdd ∧ Nonempty (Book j) := by
  obtain ⟨D, ⟨R⟩⟩ := exists_realization C
  obtain ⟨ab⟩ := R.ab
  exact ⟨D, ab, R.copy.F, inferInstance, inferInstance,
    R.embeds, R.copy.strictAdd R.zero (fun _ _ => rfl), R.book⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
