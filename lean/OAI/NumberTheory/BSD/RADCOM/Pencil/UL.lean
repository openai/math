module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Extras
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Basic

/-!
# Rank ultraproduct of pencil modules

The limit is literal on objects and arrows. Choose *any* support and
width set D in the limit. All pencil conditions pass, provided the
objects fit and the widths in D eventually belong. Also NTs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet Filter

variable {ι : Type*} {C : ι → Sheet} [∀ i, (C i).Length] {T : Tower}
variable {U : Ultrafilter ι} {F G : ∀ i, Pen T (C i)}
variable {S S' : Finset ℕ} {D E : Set (HMat ℕ)} {u v d : HMat ℕ}

/-- A valid region for taking limit. -/
structure ULFits (U : Ultrafilter ι) (F : ∀ i, Pen T (C i))
    (D : Set (HMat ℕ)) : Prop where
  mem {u : HMat ℕ} : u ∈ D → ∀ᶠ i in (U : Filter ι), u ∈ (F i).dom
  obj {u : HMat ℕ} : u ∈ D → UP.Fits U (fun i => (F i).obj u)

theorem ULFits.mono (h : ULFits U F D) (hs : E ⊆ D) : ULFits U F E :=
  ⟨fun hu => h.mem (hs hu), fun hu => h.obj (hs hu)⟩

theorem ULFits.map (h : ULFits U F D) (hu : u ∈ D) (hv : v ∈ D) (s : T.A) :
    UP.FitsArr U (fun i => (F i).map u v s) :=
  .of_on (h.obj hu) (h.obj hv) (.of_forall fun i => (F i).map_on ..)

theorem ULFits.col (h : ULFits U F D) (hu : u ∈ D) (hv : u+d ∈ D) (s t : T.A) :
    UP.FitsArr U (fun i => (F i).col u d s t) :=
  (h.map hu hv s).pair (h.map hu hv t)

theorem ULFits.row (h : ULFits U F D) (hv : u+d ∈ D) (hw : u+d+d ∈ D) (s t : T.A) :
    UP.FitsArr U (fun i => (F i).row u d s t) :=
  (h.map hv hw t).neg.copair (h.map hv hw s)

variable [Small.{1} ι] [UPTheory]

section
variable (U F S D)

/-- Rank ultraproduct limit on a specified support and domain. -/
def ul (S : Finset ℕ) (D : Set (HMat ℕ)) : Pen T (UP U C) where
  supp := S
  dom := D
  obj u := UP.ob U (fun i => (F i).obj u)
  map u v s := UP.arr U (fun i => (F i).map u v s)
  map_on _ _ _ := UP.arr_on (.of_forall fun i => (F i).map_on ..)

@[simp] theorem ul_supp : (ul U F S D).supp = S := rfl
@[simp] theorem ul_dom : (ul U F S D).dom = D := rfl
@[simp] theorem ul_obj (u) : (ul U F S D).obj u = UP.ob U (fun i => (F i).obj u) := rfl
@[simp] theorem ul_map (u v s) :
    (ul U F S D).map u v s = UP.arr U (fun i => (F i).map u v s) := rfl

end

namespace ULFits

open scoped Topology in
theorem tendsto_rk (h : ULFits U F D) (hu : u ∈ D) :
    Tendsto (fun i => ((F i).obj u).rk) U (𝓝 ((ul U F S D).obj u).rk) :=
  UP.ob_rk (h.obj hu)

theorem act (h : ULFits U F D) (hd : Widths S D)
    (ha : ∀ᶠ i in (U : Filter ι), (F i).Act) : (ul U F S D).Act where
  width := hd.width
  map_one hu := by
    rw [ul_map, ul_obj, ← UP.arr_id (h.obj hu)]
    exact UP.arr_congr ((ha.and (h.mem hu)).mono fun _ ⟨ha, hu⟩ => ha.map_one hu)
  map_add {u v s t} hu hv hs ht := by
    simp only [ul_map]
    rw [← UP.arr_add (h.map hu hv s) (h.map hu hv t)]
    apply UP.arr_congr
    filter_upwards [ha, h.mem hu, h.mem hv] with i ha hu hv
    exact ha.map_add hu hv hs ht
  map_comp {u v w s t} hu hv hw hs ht := by
    simp only [ul_map]
    rw [← UP.arr_comp (h.map hv hw t) (h.map hu hv s)]
    apply UP.arr_congr
    filter_upwards [ha, h.mem hu, h.mem hv, h.mem hw] with i ha hu hv hw
    exact ha.map_comp hu hv hw hs ht

theorem linear [∀ i, (C i).Reg] [∀ i, (C i).Linear KB] (h : ULFits U F D)
    (hl : ∀ᶠ i in (U : Filter ι), (F i).Linear) : (ul U F S D).Linear where
  map_sca hu a := by
    rw [ul_map, ul_obj, ← UP.arr_sca (h.obj hu)]
    exact UP.arr_congr ((hl.and (h.mem hu)).mono fun _ ⟨hl, hu⟩ => hl.map_sca hu a)

theorem ul_col (h : ULFits U F D) (hu : u ∈ D) (hv : u+d ∈ D) (s t) :
    (ul U F S D).col u d s t = UP.arr U (fun i => (F i).col u d s t) :=
  (UP.arr_pair (h.map hu hv s) (h.map hu hv t)).symm

theorem ul_row (h : ULFits U F D) (hv : u+d ∈ D) (hw : u+d+d ∈ D) (s t) :
    (ul U F S D).row u d s t = UP.arr U (fun i => (F i).row u d s t) := by
  simp only [Pen.row, ul_map]
  rw [UP.arr_copair (h.map hv hw t).neg (h.map hv hw s), UP.arr_neg (h.map hv hw t)]

variable {s t : T.A}

theorem lexAt (h : ULFits U F D) (hu : u ∈ D) (hv : u+d ∈ D) (hw : u+d+d ∈ D)
    (hl : ∀ᶠ i in (U : Filter ι), (F i).LexAt u d s t) : (ul U F S D).LexAt u d s t := by
  rw [lexAt_iff_and, h.ul_col hu hv, h.ul_row hv hw]
  exact ⟨UP.arr_mono (h.col hu hv s t) (hl.mono fun _ => LexAt.mono),
    UP.arr_exact (h.col hu hv s t) (h.row hv hw s t) (hl.mono fun _ => LexAt.exact)⟩

theorem exAt (h : ULFits U F D) (hu : u ∈ D) (hv : u+d ∈ D) (hw : u+d+d ∈ D)
    (hl : ∀ᶠ i in (U : Filter ι), (F i).ExAt u d s t) : (ul U F S D).ExAt u d s t := by
  rw [ExAt, h.ul_col hu hv, h.ul_row hv hw]
  exact UP.arr_shortExact (h.col hu hv s t) (h.row hv hw s t) hl

omit [Small.{1} ι] [UPTheory] in
private theorem diff_supp {D : Set (HMat ℕ)} {u d : HMat ℕ} (hw : Widths S D)
    (hu : u ∈ D) (hv : u+d ∈ D) : d.On S := by
  simpa using ((hw.width hv).sub (hw.width hu)).on

theorem lex (h : ULFits U F D) (hd : Domain S D)
    (hl : ∀ᶠ i in (U : Filter ι), (F i).Lex) : (ul U F S D).Lex :=
  { hd, h.act hd.toWidths (hl.mono fun _ => Lex.toAct) with
    lexAt hu hon hs hp := by
      have hv := hd.add_step hu hon hs
      apply h.lexAt hu hv (hd.add_step hv hon hs)
      filter_upwards [hl, h.mem hu, h.mem hv] with i hl hu hv
      exact hl.lexAt hu (diff_supp hl.toWidths hu hv) hs hp }

theorem ex (h : ULFits U F D) (hd : Domain S D)
    (hl : ∀ᶠ i in (U : Filter ι), (F i).Ex) : (ul U F S D).Ex :=
  { h.lex hd (hl.mono fun _ => Ex.toLex) with
    epi hu hon hs hp := by
      have hv := hd.add_step hu hon hs
      rw [h.ul_row hv (hd.add_step hv hon hs)]
      apply UP.arr_epi (h.row hv (hd.add_step hv hon hs) ..)
      filter_upwards [hl, h.mem hu, h.mem hv] with i hl hu hv
      exact hl.epi hu (diff_supp hl.toWidths hu hv) hs hp }

section
variable [∀ i, (C i).Reg] [T.Laws] [Laws]

omit [Small.{1} ι] [UPTheory] [Laws] in
private theorem axis (hd : Grid S D) {i} (hi : i ∈ S) (hu : u ∈ D) :
    u + HMat.diagId {i} ∈ D := by
  simpa using hd.step hu hi (show (0:ℚ) ≤ 1 by simp)

theorem rawLex (h : ULFits U F D) (hd : Grid S D)
    (hl : ∀ᶠ i in (U : Filter ι), (F i).RawLex) : (ul U F S D).RawLex := by
  apply RawLex.of_axis hd (h.act hd.toWidths (hl.mono fun _ => RawLex.toAct))
  intro i hi u hu s t hp
  have hv := axis hd hi hu
  have hw := axis hd hi hv
  apply h.lexAt hu hv hw
  filter_upwards [hl, h.mem hu, h.mem hv, h.mem hw] with j hl hu hv hw
  exact hl.lexAt hu hv hw (diff_supp hl.toWidths hu hv) (.axis i) hp

theorem rawEx (h : ULFits U F D) (hd : Grid S D)
    (hl : ∀ᶠ i in (U : Filter ι), (F i).RawEx) : (ul U F S D).RawEx := by
  apply RawEx.of_axis hd (h.act hd.toWidths (hl.mono fun _ => RawEx.toAct))
  intro i hi u hu s t hp
  have hv := axis hd hi hu
  have hw := axis hd hi hv
  apply h.exAt hu hv hw
  filter_upwards [hl, h.mem hu, h.mem hv, h.mem hw] with j hl hu hv hw
  exact hl.exAt hu hv hw (diff_supp hl.toWidths hu hv) (.axis i) hp

end

variable {a : ∀ i, HMat ℕ → (C i).Arr}
  {R : Set (HMat ℕ)} {R' : ι → Set (HMat ℕ)}

theorem homOn (hf : ULFits U F R) (hg : ULFits U G R)
    (hr : ∀ u ∈ R, ∀ᶠ i in (U : Filter ι), u ∈ R' i)
    (ha : ∀ᶠ i in (U : Filter ι), (F i).HomOn (G i) (a i) (R' i)) :
    (ul U F S D).HomOn (ul U G S' E) (fun u => UP.arr U (fun i => a i u)) R := by
  have h {u} (hu : u ∈ R) := (ha.and (hr u hu)).mono fun _ ⟨ha, hu⟩ => ha.on hu
  have k {u} (hu : u ∈ R) := UP.FitsArr.of_on (hf.obj hu) (hg.obj hu) (h hu)
  refine ⟨fun hu => UP.arr_on (h hu), ?_⟩
  intro u v s hu hv hs
  rw [ul_map, ul_map, ← UP.arr_comp (hg.map hu hv _) (k hu),
    ← UP.arr_comp (k hv) (hf.map hu hv _)]
  apply UP.arr_congr
  filter_upwards [ha, hr u hu, hr v hv] with i ha hu hv
  exact ha.natural hu hv hs

theorem isoOn (hf : ULFits U F R) (hg : ULFits U G R)
    (hr : ∀ u ∈ R, ∀ᶠ i in (U : Filter ι), u ∈ R' i)
    (ha : ∀ᶠ i in (U : Filter ι), (F i).IsoOn (G i) (a i) (R' i)) :
    (ul U F S D).IsoOn (ul U G S' E) (fun u => UP.arr U (fun i => a i u)) R :=
  { hf.homOn hg hr (ha.mono fun _ => IsoOn.toHomOn) with
    isIso {u} hu := by
      have h := ha.and (hr u hu)
      exact UP.arr_iso (.of_on (hf.obj hu) (hg.obj hu) (h.mono fun _ ⟨ha, hu⟩ => ha.on hu))
        (h.mono fun _ ⟨ha, hu⟩ => ha.isIso hu) }

theorem hom (hf : ULFits U F D) (hg : ULFits U G E)
    (ha : ∀ᶠ i in (U : Filter ι), (F i).Hom (G i) (a i)) :
    (ul U F S D).Hom (ul U G S' E) (fun u => UP.arr U (fun i => a i u)) :=
  (hf.mono Set.inter_subset_left).homOn (hg.mono Set.inter_subset_right)
    (fun _ hu => (hf.mem hu.1).and (hg.mem hu.2)) ha

theorem iso (hf : ULFits U F D) (hg : ULFits U G E)
    (ha : ∀ᶠ i in (U : Filter ι), (F i).Iso (G i) (a i)) :
    (ul U F S D).Iso (ul U G S' E) (fun u => UP.arr U (fun i => a i u)) :=
  (hf.mono Set.inter_subset_left).isoOn (hg.mono Set.inter_subset_right)
    (fun _ hu => (hf.mem hu.1).and (hg.mem hu.2)) ha

end ULFits

end OAI.NumberTheory.BSD.RADCOM.Pen
