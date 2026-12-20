module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Diagram
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Submodule
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Domain

/-!
# Exactness of pencil cuts

Interaction of lex and flat cuts with submodules and quotients.
From the pencilwise lemmas in `Diagram`.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet

variable {T : Tower} {C : Sheet} {F G : Pen T C}
  {X Y : HMat ℕ → C.Cut} {u d : HMat ℕ} {s t : T.A} {a : HMat ℕ → C.Arr}

lemma Widths.on_step {S D} (h : Widths S D) (hu : u ∈ D) (hv : u+d ∈ D) : d.On S := by
  simpa using ((h.width hv).sub (h.width hu)).on

lemma Separated.lexCut_bot (h : F.Separated) : F.LexCut ⊥ where
  toStable := F.stable_bot
  detect hu hv hs hp := detect_bot_iff.mpr (h.mono hu (h.on_step hu hv) hs hp)

lemma Separated.flatCut_bot (h : F.Separated) : F.FlatCut ⊥ :=
  h.lexCut_bot.flatCut_bot

lemma Ex.flatCut_full (h : F.Ex) : F.FlatCut F.full where
  toLexCut := F.lexCut_full
  generate hu hv _ hs hp := generate_full_iff.mpr (h.epi hu (h.on_step hu hv) hs hp)

lemma Lex.ex_of_flatCut_full (h : F.Lex) (hx : F.FlatCut F.full) : F.Ex where
  toLex := h
  epi hu hd hs hp :=
    let hv := h.add_step hu hd hs
    generate_full_iff.mp (hx.generate hu hv (h.add_step hv hd hs) hs hp)

/-! ## Kernel and image -/

namespace HomOn

lemma lexCut_ker (ha : F.HomOn G a F.dom) (hg : G.Separated) (hD : F.dom ⊆ G.dom) :
    F.LexCut (fun u => (a u).ker) :=
  hg.lexCut_bot.comap hD ha

lemma lexCut_im (ha : F.HomOn G a G.dom) (hf : F.Lex) (hg : G.Lex)
    (hD : G.dom ⊆ F.dom) (hk : (F.over G.dom).FlatCut (fun u => (a u).ker)) :
    G.LexCut (fun u => (a u).im) where
  toStable := ha.stable_im
  detect hu hv hs hp :=
    let hw := hg.add_step hv (hg.on_step hu hv) hs
    ha.detect_im hu hv hw hp
      (hf.lexAt (hD hu) (hf.on_step (hD hu) (hD hv)) hs hp)
      (hg.lexAt hu (hg.on_step hu hv) hs hp)
      (hk.generate hu hv hw hs hp)

lemma flatCut_im_of_lexCut (ha : F.HomOn G a G.dom) (hf : F.Ex)
    (hD : G.dom ⊆ F.dom) (hk : G.LexCut (fun u => (a u).im)) :
    G.FlatCut (fun u => (a u).im) where
  toLexCut := hk
  generate hu hv hw hs hp :=
    ha.generate_im hv hw hp (hf.epi (hD hu) (hf.on_step (hD hu) (hD hv)) hs hp)

lemma flatCut_im (ha : F.HomOn G a G.dom) (hf : F.Ex) (hg : G.Lex)
    (hD : G.dom ⊆ F.dom) (hk : (F.over G.dom).FlatCut (fun u => (a u).ker)) :
    G.FlatCut (fun u => (a u).im) :=
  ha.flatCut_im_of_lexCut hf hD (ha.lexCut_im hf.toLex hg hD hk)

lemma flatCut_ker (ha : F.HomOn G a F.dom) (hf : F.Ex) (hg : G.Lex)
    (hD : F.dom ⊆ G.dom) (hi : (G.over F.dom).LexCut (fun u => (a u).im)) :
    F.FlatCut (fun u => (a u).ker) where
  toLexCut := ha.lexCut_ker hg.toSeparated hD
  generate hu hv hw hs hp :=
    ha.generate_ker hu hv hw hp
      (hf.exAt hu (hf.on_step hu hv) hs hp)
      (hg.lexAt (hD hu) (hg.on_step (hD hu) (hD hv)) hs hp)
      (hi.detect hu hv hs hp)

lemma lexCut_im_of_mono (ha : F.HomOn G a G.dom) (hm : ∀ u ∈ G.dom, (a u).Mono)
    (hf : F.Lex) (hg : G.Lex) (hD : G.dom ⊆ F.dom) :
    G.LexCut (fun u => (a u).im) :=
  ha.lexCut_im hf hg hD ((hf.toSeparated.flatCut_bot.over hD).congr
    (fun _ hu => (hm _ hu).ker.symm))

lemma flatCut_im_of_mono (ha : F.HomOn G a G.dom) (hm : ∀ u ∈ G.dom, (a u).Mono)
    (hf : F.Ex) (hg : G.Lex) (hD : G.dom ⊆ F.dom) :
    G.FlatCut (fun u => (a u).im) :=
  ha.flatCut_im_of_lexCut hf hD (ha.lexCut_im_of_mono hm hf.toLex hg hD)

lemma flatCut_ker_of_epi (ha : F.HomOn G a F.dom) (he : ∀ u ∈ F.dom, (a u).Epi)
    (hf : F.Ex) (hg : G.Lex) (hD : F.dom ⊆ G.dom) :
    F.FlatCut (fun u => (a u).ker) := by
  apply ha.flatCut_ker hf hg hD
  exact (G.lexCut_full.over hD).congr (fun u hu => by rw [full, (he u hu).im, (ha.on hu).tgt])

/-! ## Transfer along a monomorphism -/

variable [T.BasicLaws]

lemma separated_of_mono (ha : F.HomOn G a F.dom) (hm : ∀ u ∈ F.dom, (a u).Mono)
    (hd : Domain F.supp F.dom) (hD : F.dom ⊆ G.dom) (hg : G.Separated) :
    F.Separated :=
  { hd, ha.act_of_mono hm hd.toWidths hD hg.toAct with
    mono := fun hu ho hs hp =>
      let hv := hd.add_step hu ho hs
      ha.mono_col hu hv hp (hm _ hu)
        (hg.mono (hD hu) (hg.on_step (hD hu) (hD hv)) hs hp) }

lemma lex_of_mono (ha : F.HomOn G a F.dom) (hm : ∀ u ∈ F.dom, (a u).Mono)
    (hd : Domain F.supp F.dom) (hD : F.dom ⊆ G.dom) (hg : G.Lex)
    (hi : (G.over F.dom).LexCut (fun u => (a u).im)) : F.Lex :=
  { hd, ha.act_of_mono hm hd.toWidths hD hg.toAct with
    lexAt := fun hu ho hs hp =>
      let hv := hd.add_step hu ho hs
      let hw := hd.add_step hv ho hs
      (ha.lexAt_iff_detect_im hu hv hw hp
        (hg.lexAt (hD hu) (hg.on_step (hD hu) (hD hv)) hs hp)
        (hm _ hu) (hm _ hv) (hm _ hw)).mpr (hi.detect hu hv hs hp) }

lemma ex_of_mono (ha : F.HomOn G a F.dom) (hm : ∀ u ∈ F.dom, (a u).Mono)
    (hd : Domain F.supp F.dom) (hD : F.dom ⊆ G.dom) (hg : G.Lex)
    (hi : (G.over F.dom).FlatCut (fun u => (a u).im)) : F.Ex where
  toLex := ha.lex_of_mono hm hd hD hg hi.toLexCut
  epi hu ho hs hp :=
    let hv := hd.add_step hu ho hs
    let hw := hd.add_step hv ho hs
    (ha.generate_im_iff_epi hv hw hp (hm _ hw)).mp (hi.generate hu hv hw hs hp)

/-! ## Transfer along an epimorphism -/

lemma separated_of_epi (ha : F.HomOn G a G.dom) (he : ∀ u ∈ G.dom, (a u).Epi)
    (hd : Domain G.supp G.dom) (hD : G.dom ⊆ F.dom) (hf : F.Act)
    (hk : (F.over G.dom).LexCut (fun u => (a u).ker)) : G.Separated :=
  { hd, ha.act_of_epi he hd.toWidths hD hf with
    mono := fun hu ho hs hp =>
      let hv := hd.add_step hu ho hs
      (ha.detect_ker_iff_mono hu hv hp (he _ hu)).mp (hk.detect hu hv hs hp) }

lemma lex_of_epi (ha : F.HomOn G a G.dom) (he : ∀ u ∈ G.dom, (a u).Epi)
    (hd : Domain G.supp G.dom) (hD : G.dom ⊆ F.dom) (hf : F.Lex)
    (hk : (F.over G.dom).FlatCut (fun u => (a u).ker)) : G.Lex :=
  { hd, ha.act_of_epi he hd.toWidths hD hf.toAct with
    lexAt := fun hu ho hs hp =>
      let hv := hd.add_step hu ho hs
      let hw := hd.add_step hv ho hs
      ha.lexAt_of_ker hu hv hw hp
        (hf.lexAt (hD hu) (hf.on_step (hD hu) (hD hv)) hs hp)
        (he _ hu) (he _ hv)
        (hk.detect hu hv hs hp) (hk.generate hu hv hw hs hp) }

lemma ex_of_epi (ha : F.HomOn G a G.dom) (he : ∀ u ∈ G.dom, (a u).Epi)
    (hd : Domain G.supp G.dom) (hD : G.dom ⊆ F.dom) (hf : F.Ex)
    (hk : (F.over G.dom).FlatCut (fun u => (a u).ker)) : G.Ex where
  toLex := ha.lex_of_epi he hd hD hf.toLex hk
  epi hu ho hs hp :=
    let hv := hd.add_step hu ho hs
    let hw := hd.add_step hv ho hs
    ha.epi_row hv hw hp (he _ hw) (hf.epi (hD hu) (hf.on_step (hD hu) (hD hv)) hs hp)

end HomOn

/-! ## The canonical inclusion -/

section
variable [C.Reg]

lemma Stable.sub_lexAt_iff (h : F.Stable X) (hu : u ∈ F.dom)
    (hv : u+d ∈ F.dom) (hw : u+d+d ∈ F.dom) (hp : T.Pencil d s t) (hf : F.LexAt u d s t) :
    (F.sub X).LexAt u d s t ↔ F.Detect X u (u+d) s t := by
  rw [h.incl.lexAt_iff_detect_im hu hv hw hp hf
    (F.mono_incl ..) (F.mono_incl ..) (F.mono_incl ..)]
  simp only [Detect, h.im_incl hu, h.im_incl hv]

lemma Stable.sub_epi_iff (h : F.Stable X)
    (hv : u+d ∈ F.dom) (hw : u+d+d ∈ F.dom) (hp : T.Pencil d s t) :
    ((F.sub X).row u d s t).Epi ↔ F.Generate X (u+d) (u+d+d) s t := by
  rw [← h.incl.generate_im_iff_epi hv hw hp (F.mono_incl ..)]
  simp only [Generate, h.im_incl hv, h.im_incl hw]

lemma Lex.lexCut_of_sub (hf : F.Lex) (h : F.Stable X) (hs : (F.sub X).Lex) :
    F.LexCut X :=
  (h.incl.lexCut_im_of_mono (fun _ _ => F.mono_incl ..) hs hf (fun _ hu => hu)).congr
    (fun _ hu => h.im_incl hu)

lemma Lex.flatCut_of_sub (hf : F.Lex) (h : F.Stable X) (hs : (F.sub X).Ex) :
    F.FlatCut X :=
  (h.incl.flatCut_im_of_mono (fun _ _ => F.mono_incl ..) hs hf (fun _ hu => hu)).congr
    (fun _ hu => h.im_incl hu)

variable [T.BasicLaws]

lemma Separated.sub (hf : F.Separated) (h : F.Stable X) : (F.sub X).Separated :=
  h.incl.separated_of_mono (fun _ _ => F.mono_incl ..)
    hf.toDomain (fun _ hu => hu) hf

lemma LexCut.sub (h : F.LexCut X) (hf : F.Lex) : (F.sub X).Lex :=
  h.incl.lex_of_mono (fun _ _ => F.mono_incl ..) hf.toDomain (fun _ hu => hu) hf
    (h.congr (fun _ hu => (h.im_incl hu).symm))

lemma FlatCut.sub (h : F.FlatCut X) (hf : F.Lex) : (F.sub X).Ex :=
  h.incl.ex_of_mono (fun _ _ => F.mono_incl ..) hf.toDomain (fun _ hu => hu) hf
    (h.congr (fun _ hu => (h.im_incl hu).symm))

lemma Lex.lexCut_iff (hf : F.Lex) (h : F.Stable X) :
    F.LexCut X ↔ (F.sub X).Lex :=
  ⟨fun hx => hx.sub hf, hf.lexCut_of_sub h⟩

lemma Lex.flatCut_iff (hf : F.Lex) (h : F.Stable X) :
    F.FlatCut X ↔ (F.sub X).Ex :=
  ⟨fun hx => hx.sub hf, hf.flatCut_of_sub h⟩

end

/-! ## The canonical projection -/

section
variable [C.Coker]

lemma Stable.lexCut_of_quot (h : F.Stable X) (hq : (F.quot X).Separated) :
    F.LexCut X :=
  (h.proj.lexCut_ker hq (fun _ hu => hu)).congr (fun _ hu => h.ker_proj hu)

lemma Stable.flatCut_of_quot (h : F.Stable X) (hf : F.Ex) (hq : (F.quot X).Lex) :
    F.FlatCut X :=
  (h.proj.flatCut_ker_of_epi (fun _ _ => F.epi_proj ..) hf hq (fun _ hu => hu)).congr
    (fun _ hu => h.ker_proj hu)

variable [T.BasicLaws]

lemma LexCut.quot_separated (h : F.LexCut X) (hd : Domain F.supp F.dom) (hf : F.Act) :
    (F.quot X).Separated :=
  h.proj.separated_of_epi (fun _ _ => F.epi_proj ..)
    hd (fun _ hu => hu) hf
    (h.congr (fun _ hu => (h.ker_proj hu).symm))

lemma LexCut.quot (h : F.LexCut X) (hf : F.Separated) : (F.quot X).Separated :=
  h.quot_separated hf.toDomain hf.toAct

lemma FlatCut.quot_lex (h : F.FlatCut X) (hf : F.Lex) : (F.quot X).Lex :=
  h.proj.lex_of_epi (fun _ _ => F.epi_proj ..) hf.toDomain (fun _ hu => hu) hf
    (h.congr (fun _ hu => (h.ker_proj hu).symm))

lemma FlatCut.quot (h : F.FlatCut X) (hf : F.Ex) : (F.quot X).Ex :=
  h.proj.ex_of_epi (fun _ _ => F.epi_proj ..) hf.toDomain (fun _ hu => hu) hf
    (h.congr (fun _ hu => (h.ker_proj hu).symm))

lemma Separated.lexCut_iff_quot (hf : F.Separated) (h : F.Stable X) :
    F.LexCut X ↔ (F.quot X).Separated :=
  ⟨fun hx => hx.quot hf, h.lexCut_of_quot⟩

lemma Ex.flatCut_iff_quot (hf : F.Ex) (h : F.Stable X) :
    F.FlatCut X ↔ (F.quot X).Ex :=
  ⟨fun hx => hx.quot hf, fun hq => h.flatCut_of_quot hf hq.toLex⟩

end

/-! ## Cell -/

section
variable [T.BasicLaws] [C.Ab]

lemma LexCut.cell (hx : F.LexCut X) (hy : F.Stable Y) (hf : F.Separated) :
    (F.cell X Y).Separated :=
  (hx.comap_incl hy).quot (hf.sub hy)

lemma FlatCut.cell_lex (hx : F.FlatCut X) (hy : F.LexCut Y)
    (hle : ∀ u ∈ F.dom, X u ≤ Y u) (hf : F.Lex) :
    (F.cell X Y).Lex :=
  (hx.comap_incl hy.toStable hle).quot_lex (hy.sub hf)

lemma FlatCut.cell (hx : F.FlatCut X) (hy : F.FlatCut Y)
    (hle : ∀ u ∈ F.dom, X u ≤ Y u) (hf : F.Lex) :
    (F.cell X Y).Ex :=
  (hx.comap_incl hy.toStable hle).quot (hy.sub hf)

end

end OAI.NumberTheory.BSD.RADCOM.Pen
