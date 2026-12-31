module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Table
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Polish
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Accounting
import OAI.NumberTheory.Langlands.AFBasic

/-! Strict arrows via lifting and operations on tiles. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down
namespace Atelier

open scoped Ac
open Spindle

variable {G : Ac} [Abel G] {J : Type} {S : Atelier G J} {j : J}
  {X Y Z W : G} {x : S.M X} {y : S.M Y} {z : S.M Z} {w : S.M W}
  {f : Mor X Y} {g : Mor Z W}

theorem Good.toSub (hf : S.Good j x y f) (m : f.Monic)
    (lift : ∀ {Z} (z : S.M Z) (g : Mor Z X), S.Good j z y (g ≫ₐ f) → S.Good j z x g) :
    S.Sub j x y f := by
  have s := S.sub_span j y m
  have r := (lift (S.span y (.mono f m)) (aid X) (by rw [Mor.aid_seq]; exact s.good)).total
  refine ⟨hf, m, le_antisymm ?_ (hf.range m)⟩
  rw [s.degree]
  simpa [S.d_bot] using r

theorem Good.toQu (hf : S.Good j x y f) (e : f.Epic)
    (desc : ∀ {Z} (z : S.M Z) (g : Mor Y Z), S.Good j x z (f ≫ₐ g) → S.Good j y z g) :
    S.Qu j x y f := by
  have s := S.qu_span j x e
  have r := (desc (S.span x (.epi f e)) (aid Y) (by rw [Mor.seq_aid]; exact s.good)).total
  refine ⟨hf, e, le_antisymm ?_ ?_⟩
  · rw [add_comm]; simpa only [e.range] using hf.total
  · conv_rhs => rw [s.degree]
    exact add_le_add_right (by simpa [S.d_bot] using r) _

theorem Sub.map (h : S.Sub j x y f) (k : S.Sub j z w g) :
    S.Sub j (S.plus x z) (S.plus y w) (bip.map f g) where
  good := h.good.map k.good
  monic := Mor.monic_iff_ker.mpr (by simp [bip.ker_map, h.monic.ker, k.monic.ker])
  degree := by rw [bip.range_map, S.d_plus, S.plus_top, h.degree, k.degree]

theorem qu_fst (S : Atelier G J) (j x y) :
    S.Qu j (S.plus (X := X) (Y := Y) x y) x bip.fst := by
  apply (S.good_fst ..).toQu (bip.short_inr X Y).epic
  intro _ _ _ h
  simpa using (S.good_inl ..).seq h

theorem qu_snd (S : Atelier G J) (j x y) :
    S.Qu j (S.plus (X := X) (Y := Y) x y) y bip.snd := by
  apply (S.good_snd ..).toQu (bip.short_inl X Y).epic
  intro _ _ _ h
  simpa using (S.good_inr ..).seq h

namespace Tile

theorem full (x : S.M X) : S.Tile x ⊥ ⊤ x :=
  ⟨_, S.part_refl x, Sq.refl_lo _, Sq.refl_hi _⟩

variable {U V : Sb X} (h : S.Tile x U V y)
include h

theorem le : U ≤ V := by
  obtain ⟨q, _, rfl, rfl⟩ := h
  exact q.lo_le_hi

theorem ofSub {i : Mor X Z} (s : S.Sub S.tr x z i) :
    S.Tile z (i.push U) (i.push V) y := by
  obtain ⟨q, k, rfl, rfl⟩ := h
  exact ⟨_, s.part.seq k, by rw [Sq.seq_lo, Sq.mono_pull], by rw [Sq.seq_hi, Sq.mono_pull]⟩

theorem ofQu {p : Mor Z X} (s : S.Qu S.tr z x p) :
    S.Tile z (p.pull U) (p.pull V) y := by
  obtain ⟨q, k, rfl, rfl⟩ := h
  exact ⟨_, s.part.seq k, by rw [Sq.seq_lo, Sq.epi_pull], by rw [Sq.seq_hi, Sq.epi_pull]⟩

theorem bip_left (z : S.M Z) (K : Sb Z) :
    S.Tile (S.plus x z) (U.prod K) (V.prod K) y := by
  have s : S.Sub S.tr x x (aid X) := (S.iso_refl ..).sub
  have q := (h.ofQu (S.qu_fst ..)).ofSub (s.map (S.sub_span _ z K.incl_monic))
  have e {T : G} (L : Sb X) :
      (bip.fst : Mor (bip X T) X).pull L = L.prod ⊤ := by ext; simp
  simpa [e, Sb.push_map_prod] using q

theorem bip_right (z : S.M Z) (K : Sb Z) :
    S.Tile (S.plus z x) (K.prod U) (K.prod V) y := by
  have s : S.Sub S.tr x x (aid X) := (S.iso_refl ..).sub
  have q := (h.ofQu (S.qu_snd ..)).ofSub ((S.sub_span _ z K.incl_monic).map s)
  have e {T : G} (L : Sb X) :
      (bip.snd : Mor (bip T X) X).pull L = Sb.prod ⊤ L := by ext; simp
  simpa [e, Sb.push_map_prod] using q

end Tile

theorem exists_iso (x : S.M X) (e : IsoA X Y) : ∃ y : S.M Y, S.Iso S.tr x y e := by
  have h := S.qu_span S.tr x e.hom_epic
  refine ⟨_, h.good.iso ?_⟩
  conv_rhs => rw [h.degree, e.hom_monic.ker, S.d_bot, zero_add]

theorem good_sum {α : Type*} {f : α → Mor X Y} (s : Finset α)
    (h : ∀ i ∈ s, S.Good j x y (f i)) : S.Good j x y (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact S.good_zero ..
  | insert i s hne ih =>
    rw [Finset.sum_insert hne]
    exact (h i (by simp)).add (ih (fun _ hi => h _ (Finset.mem_insert_of_mem hi)))

variable {ι κ : Type} [Fintype ι] [Fintype κ] {p : Pack X Y ι}

namespace Tray

theorem one (x : S.M X) : S.Tray x (.one X) x :=
  ⟨fun _ => S.good_aid .., fun _ => S.good_aid ..⟩

variable (h : S.Tray x p y)
include h

theorem re (e : κ ≃ ι) : S.Tray x (p.re e) y :=
  ⟨fun i => h.inc (e i), fun i => h.proj (e i)⟩

theorem join {q : Pack Y Z κ} (k : S.Tray y q z) :
    S.Tray x (p.join q) z :=
  ⟨fun i => (h.inc i.1).seq (k.inc i.2), fun i => (k.proj i.2).seq (h.proj i.1)⟩

theorem plus {q : Pack X Z κ} (k : S.Tray x q z) :
    S.Tray x (p.plus q) (S.plus y z) where
  inc
    | .inl i => (h.inc i).seq (S.good_inl ..)
    | .inr i => (k.inc i).seq (S.good_inr ..)
  proj
    | .inl i => (S.good_fst ..).seq (h.proj i)
    | .inr i => (S.good_snd ..).seq (k.proj i)

theorem out {f : Mor Y Z} (k : ∀ i, S.Sound x z (p.inc i ≫ₐ f)) : S.Sound y z f := by
  rw [← Mor.aid_seq f, ← p.total, Mor.sum_seq]
  exact good_sum _ fun i _ => by rw [Mor.seq_assoc]; exact (h.proj i).seq (k i)

theorem into {f : Mor Z Y} (k : ∀ i, S.Sound z x (f ≫ₐ p.proj i)) : S.Sound z y f := by
  rw [← Mor.seq_aid f, ← p.total, Mor.seq_sum]
  exact good_sum _ fun i _ => by rw [← Mor.seq_assoc]; exact (k i).seq (h.inc i)

theorem map {q : Pack Z W ι} (k : S.Tray z q w) {f : Mor X Z} (hf : S.Sound x z f) :
    S.Sound y w (p.map q f) :=
  h.out fun i => by rw [p.inc_map]; exact hf.seq (k.inc i)

theorem iso {q : Pack Z W ι} (k : S.Tray z q w) {e : IsoA X Z} (he : S.Iso S.tr x z e) :
    S.Iso S.tr y w (p.iso q e) :=
  ⟨h.map k he.hom, k.map h he.inv⟩

end Tray

variable (S)

theorem col_tray (c : Col) (x : S.M X) : S.Tray x (c.pack X) (S.col c x) := by
  induction c with
  | zero => exact ⟨fun i => Empty.elim i, fun i => Empty.elim i⟩
  | one => exact Tray.one x
  | plus _ _ a b => exact a.plus b

theorem exists_tray (x : S.M X) (p : Pack X Y ι) : ∃ y, S.Tray x p y := by
  obtain ⟨c, ⟨e⟩⟩ := Col.exists_pos ι
  let q := (c.pack X).re e
  have k : S.Tray x q (S.col c x) := (S.col_tray c x).re e
  obtain ⟨y, h⟩ := exists_iso (S.col c x) (q.iso p (.refl X))
  refine ⟨y, ⟨fun i => ?_, fun i => ?_⟩⟩
  · simpa [Pack.iso] using (k.inc i).seq h.hom
  · simpa [Pack.iso] using h.inv.seq (k.proj i)

/-- Chosen model on copies. -/
def tray (x : S.M X) (p : Pack X Y ι) : S.M Y :=
  (S.exists_tray x p).choose

theorem tray_ok (x : S.M X) (p : Pack X Y ι) :
    S.Tray x p (S.tray x p) :=
  (S.exists_tray x p).choose_spec

end Atelier
end OAI.NumberTheory.Langlands.FundamentalCurve.Down

/-! Strictness from pencil splittings, e.g., paid arrow criteria in `ED.Code.StarAction`. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down
namespace Atelier.Table

open scoped Ac
open Spindle ED

variable {G : Ac} [Abel G] {J : Type} {S : Atelier G J}
  [Division] {d : Type} [Fintype d] {A : Diagram d G}
  {ι κ : Type} [Fintype ι] [Fintype κ] {W V : Width d}

/-- Every entry is a section. -/
def Entries (A : Diagram d G)
    (f : Mor (bipro fun _ : ι => A W) (bipro fun _ : κ => A V)) :=
  ∀ j i, ∃ a, bipro.entry f j i = A.map a

variable (T : S.Table A)
  {x : S.M (bipro fun _ : ι => A W)} {y : S.M (bipro fun _ : κ => A V)}
  (X : S.Tray (T.m W) (.biproPack _ ι) x)
  (Y : S.Tray (T.m V) (.biproPack _ κ) y)
  {f : Mor (bipro fun _ : ι => A W) (bipro fun _ : κ => A V)}

include X Y

theorem sound (hf : Entries A f) : S.Sound x y f := by
  apply Y.into
  intro j
  apply X.out
  intro i
  change S.Sound _ _ (bipro.entry f j i)
  obtain ⟨_, h⟩ := hf j i
  rw [h]
  exact T.sec _

theorem paidMono (hf : Entries A f) (split : ∃ r, ∀ U, U - W = twice r →
    ∀ a : Division.Arrow W U, ∃ g, Entries A g ∧ f ≫ₐ g = bipro.map fun _ => A.map a) :
    S.Sub S.tr x y f := by
  obtain ⟨r, k⟩ := split
  obtain ⟨z, Z⟩ := S.exists_tray (T.m (W + twice r)) (.biproPack _ ι)
  have one (a : Division.Arrow W (W + twice r)) (i : ι) :
      ∃ g, S.Sound y (T.m _) g ∧ f ≫ₐ g = bipro.proj _ i ≫ₐ A.map a := by
    obtain ⟨g, hg, e⟩ := k _ (by simp) a
    exact ⟨_, (T.sound Y Z hg).seq (Z.proj i), by
      rw [← Mor.seq_assoc, e]; exact bipro.map_proj ..⟩
  have both (i : ι) : ∃ g,
      S.Sound y (S.plus (T.m _) (T.m _)) g ∧
      f ≫ₐ g = bipro.proj _ i ≫ₐ pinc A W r := by
    obtain ⟨_, h, e⟩ := one (Division.sqS W r) i
    obtain ⟨_, h', e'⟩ := one (Division.sqT W r) i
    exact ⟨_, h.lift h', by rw [bip.seq_lift, e, e', ← bip.seq_lift]; rfl⟩
  apply (T.sound X Y hf).toSub
  · apply Mor.monic_of_cancel
    intro _ a b e
    apply bipro.ext_in
    intro i
    obtain ⟨g, _, r'⟩ := both i
    apply (T.sub W r).monic.cancel.mp
    rw [Mor.seq_assoc, Mor.seq_assoc, ← r', ← Mor.seq_assoc, e, Mor.seq_assoc]
  · intro _ _ a h
    apply X.into
    intro i
    obtain ⟨g, hg, e⟩ := both i
    apply (T.sub W r).lift
    change S.Sound _ _ ((a ≫ₐ bipro.proj _ i) ≫ₐ _)
    rw [Mor.seq_assoc, ← e, ← Mor.seq_assoc]
    exact h.seq hg

theorem paidEpi (hf : Entries A f) (split : ∃ r, ∀ U, V - U = twice r →
    ∀ a : Division.Arrow U V, ∃ g, Entries A g ∧ g ≫ₐ f = bipro.map fun _ => A.map a) :
    S.Qu S.tr x y f := by
  obtain ⟨r, k⟩ := split
  obtain ⟨U, rfl⟩ : ∃ U, V = U + twice r := ⟨V - twice r, by simp⟩
  obtain ⟨z, Z⟩ := S.exists_tray (T.m U) (.biproPack _ κ)
  have one (a : Division.Arrow U (U + twice r)) (i : κ) :
      ∃ g, S.Sound (T.m U) x g ∧ g ≫ₐ f = A.map a ≫ₐ bipro.incl (fun _ : κ => A (U + twice r)) i := by
    obtain ⟨g, hg, e⟩ := k _ (by simp) a
    exact ⟨_, (Z.inc i).seq (T.sound Z X hg), by
      rw [Mor.seq_assoc, e]; exact bipro.incl_map ..⟩
  have both (i : κ) : ∃ g,
      S.Sound (S.plus (T.m U) (T.m U)) x g ∧
      g ≫ₐ f = pquo A U r ≫ₐ bipro.incl (fun _ : κ => A (U + twice r)) i := by
    obtain ⟨_, h, e⟩ := one (Division.sqT U r) i
    obtain ⟨_, h', e'⟩ := one (Division.sqS U r) i
    exact ⟨_, h.neg.desc h', by
      rw [bip.desc_seq, Mor.neg_seq, e, e', ← Mor.neg_seq, ← bip.desc_seq]; rfl⟩
  apply (T.sound X Y hf).toQu
  · apply Mor.epic_of_cancel
    intro _ a b e
    apply bipro.ext_out
    intro i
    obtain ⟨g, _, r'⟩ := both i
    apply (T.qu U r).epic.cancel.mp
    rw [← Mor.seq_assoc, ← Mor.seq_assoc, ← r', Mor.seq_assoc, e, Mor.seq_assoc]
  · intro _ _ a h
    apply Y.out
    intro i
    obtain ⟨g, hg, e⟩ := both i
    apply (T.qu U r).desc
    change S.Sound _ _ (_ ≫ₐ bipro.incl (fun _ : κ => A (U + twice r)) i ≫ₐ a)
    rw [← Mor.seq_assoc, ← e, Mor.seq_assoc]
    exact hg.seq h

end Atelier.Table
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
