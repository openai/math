module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.Base
public import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.Factor
public import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.Upgrade

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Alias

open Sheet Ob Arr Filter Sheet.Map.Alias

variable {W V : Coh} [W.Core] [V.Core]

theorem test [W.Trimmed] (F : Strong W V) (s : WeakReturn F) :
    Test s.l (fun i => (s.h i).g.comp F.g) W.G.idMap
      s.A.host (fun i x => W.η.arr (s.iso i x)) where
  isIso x := by
    filter_upwards [s.isIso x] with i h
    obtain ⟨p,q⟩ := h
    refine ⟨⟨?_, ?_⟩, by wt⟩
    · rw [Map.comp_ob, Map.src_arr, p.src, (s.h i).eta_ob, F.eta_ob]
    · rw [Map.tgt_arr, p.tgt]; rfl
  cut := s.cut
  one := ⟨_, s.A.host_one, by
    filter_upwards [s.one] with i h; rwₒ [h, Map.arr_one]⟩
  plus x y := ⟨_, s.A.host_plus .., by
    filter_upwards [s.plus x y] with i h; rwₒ [h, Map.arr_plus]⟩
  mul x y := ⟨_, s.A.host_mul .., by
    filter_upwards [s.mul x y] with i h; rwₒ [h, Map.arr_mul]⟩
  spans := spans s.covers

section
variable [ComparisonTheory] [Strictifier] [Base] [Spectators]
  [W.Trimmed] [V.Trimmed] [W.Dense] [V.Dense]

theorem roundtrip (F : Strong W V) (H : Strong V W) (spec : H.Spect)
    {g : W.G.Map W.G} [g.Total] [g.PP] [g.Sym] [g.Strict]
    (η : (H.g.comp F.g).Trans g) (i : η.IsIso) (m : η.Monoidal) :
    ∃ K : Strong W W, K.g = g ∧
      (∀ A, W.Bundle A →
        W.Isom (H.c.ob (F.c.ob A)) (K.c.ob A) (η.app (W.η.ob A))) ∧
      ∃ (D : Coh) (_ : D.Core) (_ : D.Dense) (_ : D.Trimmed)
        (r : Return F D), r.roundtrip = K := by
  -- Alias H. Lift the generic triangle, then lift F over this.
  obtain ⟨D, _, _, _, r, _, H', _, α, a, b⟩ := Base.aliasing H
  obtain ⟨j, _, _, _, _, p, q, e⟩ := a.lift η i m
  obtain ⟨G, o, J⟩ := factor_given r F j p
  have out := Strong.compEq_iff.mpr o
  have spect : H'.Spect :=
    Spectators.iso (H.comp r) H' α a.isIso a.monoidal
      (Spectators.comp H r spec (Spectators.equiv r inferInstance))
  exact ⟨H'.comp G, show H'.g.comp G.g = g by rwa [J], fun X x => by
    have z := b _ (G.bundle x)
    rw [out.c_ob, G.eta_ob, J, e] at z
    exact z,
    D, _, _, _, {
      up := G, via := r, out := out, back := H', spect := spect
      roundtrip := H'.comp G
      roundtrip_eq := Strong.compEq ..
    }, rfl⟩

theorem returns (F : Strong W V) (s : WeakReturn F) : Returns F := by
  obtain ⟨g, _, _, _, _, η, iso, m, h, e⟩ := (test F s).rigidity
  choose K q using fun i => roundtrip F (s.h i) (s.spect i) (η i) (iso i) (m i)
  -- Fixation on anchors.
  have fix : Agreement s.l K (fun _ => Strong.id W) := {
    g_arr := fun f => by
      filter_upwards [h f] with i p
      rw [(q i).1, p]; rfl
    anchors := fun A a => by
      obtain ⟨x, _, t, k⟩ := s.covers a
      refine ⟨_, _, t, k, ?_⟩
      filter_upwards [e x, s.isIso x] with i p r
      have b := s.A.bundle x
      have z := (q i).2.1 _ b
      rw [p] at z
      exact z.tgt_unique (W.isom_eta ((s.h i).bundle (F.bundle b)) r.1 r.2)
  }
  -- Thus every small list of pins.
  have := s.neBot
  rintro P ⟨S, _, m⟩
  obtain ⟨i, p⟩ := (s.small (fun x : S => fix.fix x.val)).exists
  obtain ⟨_, _, _, _, r, e⟩ := (q i).2.2
  exact ⟨_, _, _, _, r, e.symm ▸ m (K i) (fun x hx => p ⟨x,hx⟩)⟩

end

theorem provideAliasTheory [ComparisonTheory] [Strictifier] [Base]
    [Reflection] [Spectators] : AliasTheory where
  returns := returns
  trims w := {
    exists_trim := fun V _ => by
      obtain ⟨_, _, _, _, H, h⟩ := w.trim V
      obtain ⟨_, _, _, _, r, _, H', _, α, a, b⟩ := Base.aliasing H
      exact ⟨_, _, _, _, H', ((h.precomp r).twist H' α a.isIso b).upgrade⟩
    factor := fun F _ H => by
      obtain ⟨G, e⟩ := factor F H
      exact ⟨G, Strong.compEq_iff.mpr e⟩
  }

end OAI.NumberTheory.BSD.RADCOM.Coh.Alias
