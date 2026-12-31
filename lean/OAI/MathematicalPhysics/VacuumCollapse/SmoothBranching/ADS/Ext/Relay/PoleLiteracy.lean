module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEvent

/-!
# Ledger literacy

Witnesses that a constructor can lift an output are often given as
rendering guarantees on **any** input representatives.
To deduce actual liftability jointly in the spectator, we can supply
such input representatives by one family: the era assumptions always
give a raw version of the entire ledger.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra ZoomCalc Silo Stage

variable [Request] [Design] [Forecast] [Zoom]

def Literate (y : Brochure) : Prop :=
  ∃ g : Hy (ℝ → Ledger ℝ), ∀ ⦃v : K⦄ ⦃w : Hy ℝ⦄, Reads v w → (y.ledger v).Link (g w)

omit [Request] [Design] [Forecast] in
private theorem graze_lift {μ} {g : K → Grazing K} (h : Lifts (Grazing.edits μ g)) (hn : μ ≠ 0) :
    ∃ r : Hy (ℝ → Grazing ℝ), ∀ ⦃v : K⦄ ⦃w : Hy ℝ⦄, Reads v w → (g v).Link (r w) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨m,hm⟩ := exists_reads μ
  refine ⟨fun w => {
    x t r p := (f ![w,t*m,p,r]).1 + (24/100-r)
    ζ t r p := (f ![w,t*m,p,r]).2.1
    a t p := (f ![w,t*m,p,0]).2.2
  }, ?_⟩
  intro v w hv
  have F {t r p : K} {t' r' p' : Hy ℝ} (ht : Reads t t') (hr : Reads r r') (hp : Reads p p') :
      Reads ((g v).x t r p - (24/100-r), (g v).ζ t r p, (g v).a t p)
        (f ![w,t'*m,p',r']) := by
    have a : Reads ![v,t*μ,p,r] ![w,t'*m,p',r'] := by
      intro i; fin_cases i
      · exact hv
      · exact ht.mul hm
      · exact hp
      · exact hr
    have k : Reads ((g v).x (t*μ/μ) r p - (24/100-r), (g v).ζ (t*μ/μ) r p,
      (g v).a (t*μ/μ) p) _ := hf (Set.mem_univ _) a
    rwa [mul_div_cancel_right₀ _ hn] at k
  refine ⟨fun ht hr hp => ?_, fun ht hr hp => (F ht hr hp).snd.fst,
    fun ht hp => (F ht Reads.zero hp).snd.snd⟩
  have c : Reads (24/100 : K) _ := (Reads.ofNat 24).div (Reads.ofNat 100) (by norm_num)
  simpa only [sub_add_cancel] using (F ht hr hp).fst.add (c.sub hr)

section
variable [Block] [Bell] [Aperture] [Vista] [AlmanacTables] [Desk] [Calendar]

theorem Event.literate {p : Province} {i y w} (h : Event p i y w) :
    Literate y := by
  obtain ⟨g,hg⟩ := graze_lift h.fair.lifts Calendar.tag_slow.pos.ne'
  obtain ⟨n,hn⟩ := h.taut.width.lifts
  refine ⟨fun v => ⟨fun x => n (v,x),g v⟩, ?_⟩
  intro v w hv
  refine ⟨?_, hg hv⟩
  intro X _ x hx
  exact hn (Set.mem_univ _) (hv.pair hx)

theorem Stagebill.OK.literate {p : Province} {a : Stagebill} (h : a.OK p) : Literate a.b :=
  Event.literate h

end

namespace Literate
variable {A B R S : Type} [Reps A R] [Reps B S]
variable {y : Brochure} (h : Literate y)
include h

/-- Joint lifting over spectator and position by spot-checking
renders over any single ledger. -/
theorem liftsOn {f : K × A → B} {U : Set (K × A)}
    (g : Hy (Ledger ℝ → R → S))
    (k : ∀ v (l : Hy (Ledger ℝ)), (y.ledger v).Link l →
      ModelsOn (fun x => f (v,x)) (g l) {x | (v,x) ∈ U}) : LiftsOn f U := by
  obtain ⟨l,hl⟩ := h
  refine ⟨fun x => g (l x.1) x.2, ?_⟩
  intro x hx r hr
  exact k x.1 _ (hl hr.fst) hx hr.snd

theorem lifts {f : K × A → B} (g : Hy (Ledger ℝ → R → S))
    (k : ∀ v (l : Hy (Ledger ℝ)), (y.ledger v).Link l →
      Models (fun x => f (v,x)) (g l)) : Lifts f :=
  h.liftsOn g k

end Literate

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
